-- Prove2me | solution 1 for ArapostathisAC.VanishingDiscount.Supplement.theorem_5_4
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:13:25.986039+00:00
-- url     : https://prove2.me/submissions/16009a44-5694-4d1c-9a99-2028f8ef446f

import Mathlib
import Definitions.hex_c4.hex_f6.Def_ArapostathisAC_VanishingDiscount_CMP
import Definitions.hex_d2.hex_fd.Def_ArapostathisAC_VanishingDiscount_StationaryChain
import Definitions.hex_4c.hex_00.Def_ArapostathisAC_VanishingDiscount_Supplement_Recurrence

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
open ArapostathisAC.VanishingDiscount

open ArapostathisAC
open ArapostathisAC.VanishingDiscount
open ArapostathisAC.VanishingDiscount.Supplement

/-- Theorem 5.4 (p. 303). Assumptions 5.1–5.3 are equivalent. Also, if for every `f ∈ Π_SD` the
corresponding process is aperiodic, then Assumptions 5.1–5.5 are equivalent. Assumption 5.3 is
read with the `n`-step transition probabilities `Pⁿ(f)(i, j)`. -/
theorem solution {A : Type*} [MetricSpace A] [MeasurableSpace A] [BorelSpace A]
    (M : CMP A) :
    (Assumption51 M ↔ Assumption52 M) ∧ (Assumption52 M ↔ Assumption53 M) ∧
    ((∀ f : StationaryPolicy M, IsAperiodic M f) →
      (Assumption51 M ↔ Assumption54 M) ∧ (Assumption51 M ↔ Assumption55 M)) := by
        classical
        -- row-vector evolution of the chain of `f`, killed outside `D`
        obtain ⟨ev, hev⟩ : ∃ ev : StationaryPolicy M → Set ℕ → (ℕ → ℝ≥0∞) → (ℕ → ℝ≥0∞),
            ∀ f D v l, ev f D v l = if l ∈ D then ∑' k, v k * M.P (k, f.1 k) {l} else 0 :=
          ⟨fun f D v l => if l ∈ D then ∑' k, v k * M.P (k, f.1 k) {l} else 0, fun _ _ _ _ => rfl⟩
        obtain ⟨δ, hδ⟩ : ∃ δ : ℕ → ℕ → ℝ≥0∞, ∀ i k, δ i k = if k = i then 1 else 0 :=
          ⟨fun i k => if k = i then 1 else 0, fun _ _ => rfl⟩
        -- ===== infrastructure: path measure → matrix world (piece INFRA) =====
        have hR1 : ∀ (f : StationaryPolicy M) (D : Set ℕ) (i t l : ℕ),
            pathMeasure M f.toPolicy i {ω | (∀ s, 1 ≤ s → s ≤ t → (ω s).1 ∈ D) ∧ (ω t).1 = l} =
              (ev f D)^[t] (δ i) l := by
          intro f D i t l
          have hinit : initMeasure f.toPolicy i = Measure.dirac (i, f.1 i) := by
            unfold initMeasure StationaryPolicy.toPolicy
            simp only [Kernel.deterministic_apply]
            exact Measure.map_dirac' measurable_prodMk_left _
          have hIP : IsProbabilityMeasure (initMeasure f.toPolicy i) := by
            rw [hinit]; infer_instance
          have hcp : ∀ t, (pathMeasure M f.toPolicy i).map (Preorder.frestrictLe t) ⊗ₘ stepKernel M f.toPolicy t =
              (pathMeasure M f.toPolicy i).map (fun x ↦ (Preorder.frestrictLe t x, x (t + 1))) := fun t =>
            Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure (X := fun _ => ℕ × A)
              (μ₀ := initMeasure f.toPolicy i) (κ := stepKernel M f.toPolicy) (a := t)
          have hlpm : ∀ t, Measurable (lastPair (A := A) t) := fun t => measurable_pi_apply _
          have hstep : ∀ t, stepKernel M f.toPolicy t =
              (M.P.comap (lastPair t) (hlpm t)) ⊗ₖ ((f.toPolicy.rule (t + 1)).comap
                (fun p => (histFin t p.1, p.2))
                (((measurable_histFin t).comp measurable_fst).prodMk measurable_snd)) := fun _ => rfl
          have hstepP : ∀ t (h : Π _ : Finset.Iic t, ℕ × A) (E : Set (ℕ × A)), MeasurableSet E →
              stepKernel M f.toPolicy t h E = ∫⁻ j, E.indicator 1 (j, f.1 j) ∂(M.P (lastPair t h)) := by
            intro t h E hE
            rw [hstep, Kernel.compProd_apply hE]
            simp only [Kernel.comap_apply]
            refine lintegral_congr fun j => ?_
            show (Kernel.deterministic (fun hist : (Fin (t+1) → ℕ × A) × ℕ => f.1 hist.2) ((measurable_from_top (f := f.1)).comp measurable_snd)) (histFin t h, j) _ = _
            rw [Kernel.deterministic_apply' _ _ (measurable_prodMk_left hE)]
            rfl
          have hIPP : IsProbabilityMeasure (pathMeasure M f.toPolicy i) := by
            unfold pathMeasure; infer_instance
          have hcpA : ∀ t (C' : Set (Π _ : Finset.Iic t, ℕ × A)) (E : Set (ℕ × A)), MeasurableSet C' →
              MeasurableSet E →
              pathMeasure M f.toPolicy i (Preorder.frestrictLe t ⁻¹' C' ∩ {ω | ω (t+1) ∈ E}) =
                ∫⁻ ω in Preorder.frestrictLe t ⁻¹' C', stepKernel M f.toPolicy t (Preorder.frestrictLe t ω) E
                  ∂(pathMeasure M f.toPolicy i) := by
            intro t C' E hC hE
            have hmeas : Measurable (fun x : ℕ → ℕ × A => (Preorder.frestrictLe t x, x (t + 1))) := by
              fun_prop
            have h1 : Preorder.frestrictLe t ⁻¹' C' ∩ {ω : ℕ → ℕ × A | ω (t+1) ∈ E} =
                (fun x : ℕ → ℕ × A => (Preorder.frestrictLe t x, x (t + 1))) ⁻¹' (C' ×ˢ E) := by
              ext ω; simp
            rw [h1, ← Measure.map_apply hmeas (hC.prod hE), ← hcp t, Measure.compProd_apply_prod hC hE,
              setLIntegral_map hC (Kernel.measurable_coe _ hE) (by fun_prop)]
          have h0 : (pathMeasure M f.toPolicy i).map (fun ω => ω 0) = Measure.dirac (i, f.1 i) := by
            unfold pathMeasure Kernel.trajMeasure
            have h1 : (fun ω : ℕ → ℕ × A => ω 0) =
                (fun x : (Π _ : Finset.Iic 0, ℕ × A) => x ⟨0, by simp⟩) ∘ Preorder.frestrictLe 0 := rfl
            rw [h1, ← Measure.map_map (by fun_prop) (by fun_prop), Measure.map_comp _ _ (by fun_prop),
              Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp,
              Measure.map_map (by fun_prop) (by fun_prop)]
            have : ((fun x : (Π _ : Finset.Iic 0, ℕ × A) => x ⟨0, by simp⟩) ∘
              (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 => ℕ × A)).symm) = id := by
              funext z; rfl
            rw [this, Measure.map_id, hinit]
          have hSm : ∀ (D : Set ℕ) t, MeasurableSet {ω : ℕ → ℕ × A | ∀ s, 1 ≤ s → s ≤ t → (ω s).1 ∈ D} := by
            intro D t
            have : {ω : ℕ → ℕ × A | ∀ s, 1 ≤ s → s ≤ t → (ω s).1 ∈ D} =
                ⋂ s, ⋂ (_ : 1 ≤ s), ⋂ (_ : s ≤ t), (fun ω : ℕ → ℕ × A => (ω s).1) ⁻¹' D := by
              ext ω; simp
            rw [this]
            exact MeasurableSet.iInter fun s => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
              (measurable_fst.comp (measurable_pi_apply s)) (MeasurableSet.of_discrete)
          have hSpre : ∀ (D : Set ℕ) t, ∃ C' : Set (Π _ : Finset.Iic t, ℕ × A), MeasurableSet C' ∧
              {ω : ℕ → ℕ × A | ∀ s, 1 ≤ s → s ≤ t → (ω s).1 ∈ D} = Preorder.frestrictLe t ⁻¹' C' := by
            intro D t
            refine ⟨{h | ∀ s : Finset.Iic t, 1 ≤ s.1 → (h s).1 ∈ D}, ?_, ?_⟩
            · have : {h : Π _ : Finset.Iic t, ℕ × A | ∀ s : Finset.Iic t, 1 ≤ s.1 → (h s).1 ∈ D} =
                  ⋂ s : Finset.Iic t, ⋂ (_ : 1 ≤ s.1), (fun h : Π _ : Finset.Iic t, ℕ × A => (h s).1) ⁻¹' D := by
                ext h; simp
              rw [this]
              exact MeasurableSet.iInter fun s => MeasurableSet.iInter fun _ =>
                (measurable_fst.comp (measurable_pi_apply s)) (MeasurableSet.of_discrete)
            · ext ω
              simp only [Set.mem_setOf_eq, Set.mem_preimage, Preorder.frestrictLe_apply]
              constructor
              · intro h s hs; exact h s.1 hs (Finset.mem_Iic.mp s.2)
              · intro h s hs hst; exact h ⟨s, Finset.mem_Iic.mpr hst⟩ hs
          have hJ : ∀ (D : Set ℕ) t,
              ((pathMeasure M f.toPolicy i).restrict {ω | ∀ s, 1 ≤ s → s ≤ t → (ω s).1 ∈ D}).map (fun ω => ω t) =
                Measure.sum (fun k => (ev f D)^[t] (δ i) k • Measure.dirac (k, f.1 k)) := by
            intro D t
            induction t with
            | zero =>
              have hu : {ω : ℕ → ℕ × A | ∀ s, 1 ≤ s → s ≤ 0 → (ω s).1 ∈ D} = Set.univ := by
                ext ω; simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]; intro s h1 h2; omega
              rw [hu, Measure.restrict_univ, h0]
              ext E hE
              rw [Measure.sum_apply _ hE, tsum_eq_single i]
              · simp [hδ]
              · intro k hk; simp [hδ, hk]
            | succ t ih =>
              ext E hE
              obtain ⟨C', hC', hCeq⟩ := hSpre D t
              have hE' : MeasurableSet (E ∩ {z : ℕ × A | z.1 ∈ D}) :=
                hE.inter (measurable_fst MeasurableSet.of_discrete)
              have hset : {ω : ℕ → ℕ × A | ∀ s, 1 ≤ s → s ≤ t + 1 → (ω s).1 ∈ D} ∩ (fun ω => ω (t+1)) ⁻¹' E =
                  Preorder.frestrictLe t ⁻¹' C' ∩ {ω : ℕ → ℕ × A | ω (t+1) ∈ E ∩ {z : ℕ × A | z.1 ∈ D}} := by
                rw [← hCeq]
                ext ω
                simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_preimage]
                constructor
                · rintro ⟨h1, h2⟩
                  exact ⟨fun s hs hst => h1 s hs (by omega), h2, h1 (t+1) (by omega) le_rfl⟩
                · rintro ⟨h1, h2, h3⟩
                  refine ⟨fun s hs hst => ?_, h2⟩
                  rcases Nat.lt_or_ge s (t+1) with h | h
                  · exact h1 s hs (by omega)
                  · have : s = t + 1 := by omega
                    subst this; exact h3
              rw [Measure.map_apply (by fun_prop) hE, Measure.restrict_apply' (hSm D _), Set.inter_comm,
                hset, hcpA t C' _ hC' hE', ← hCeq]
              simp only [hstepP _ _ _ hE']
              have hgm : Measurable (fun z : ℕ × A =>
                  ∫⁻ j, (E ∩ {z : ℕ × A | z.1 ∈ D}).indicator 1 (j, f.1 j) ∂(M.P z)) :=
                Measurable.lintegral_kernel (measurable_of_countable _)
              have hlp : ∀ ω : ℕ → ℕ × A, lastPair t (Preorder.frestrictLe t ω) = ω t := fun _ => rfl
              simp only [hlp]
              rw [← lintegral_map hgm (by fun_prop), ih, lintegral_sum_measure, Measure.sum_apply _ hE]
              simp only [lintegral_smul_measure, lintegral_dirac, lintegral_countable']
              simp only [smul_eq_mul, Measure.smul_apply, Function.iterate_succ_apply', hev,
                Measure.dirac_apply' _ hE]
              simp_rw [← ENNReal.tsum_mul_left]
              rw [ENNReal.tsum_comm]
              refine tsum_congr fun a => ?_
              by_cases ha : a ∈ D
              · simp only [ha, if_true, ← ENNReal.tsum_mul_right]
                refine tsum_congr fun k => ?_
                by_cases hE2 : (a, f.1 a) ∈ E
                · simp [Set.indicator_apply, ha, hE2]
                · simp [Set.indicator_apply, ha, hE2]
              · simp [Set.indicator_apply, ha]
          have hJl := congrArg (fun μ : Measure (ℕ × A) => μ {z | z.1 = l}) (hJ D t)
          have hl : MeasurableSet {z : ℕ × A | z.1 = l} := measurable_fst (MeasurableSet.singleton l)
          rw [Measure.map_apply (by fun_prop) hl, Measure.restrict_apply' (hSm D t), Measure.sum_apply _ hl] at hJl
          have hset : {ω : ℕ → ℕ × A | (∀ s, 1 ≤ s → s ≤ t → (ω s).1 ∈ D) ∧ (ω t).1 = l} =
              (fun ω : ℕ → ℕ × A => ω t) ⁻¹' {z | z.1 = l} ∩ {ω | ∀ s, 1 ≤ s → s ≤ t → (ω s).1 ∈ D} := by
            ext ω; simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_preimage]; tauto
          rw [hset, hJl, tsum_eq_single l]
          · simp [Measure.dirac_apply' _ hl]
          · intro k hk
            simp [Measure.dirac_apply' _ hl, hk]
        have hR0 : ∀ (f : StationaryPolicy M) (n i j : ℕ),
            nstep M f n i j = ((ev f Set.univ)^[n] (δ i) j).toReal := by
          intro f n i j
          rw [← hR1 f Set.univ i n j]
          unfold nstep
          congr 2
          ext ω; simp
        have hR2 : ∀ (f : StationaryPolicy M) (B : Set ℕ) (i : ℕ),
            meanHit M f B i = ∑' t, ∑' l, (ev f Bᶜ)^[t] (δ i) l := by
          intro f B i
          have hSm : ∀ (D : Set ℕ) t, MeasurableSet {ω : ℕ → ℕ × A | ∀ s, 1 ≤ s → s ≤ t → (ω s).1 ∈ D} := by
            intro D t
            have : {ω : ℕ → ℕ × A | ∀ s, 1 ≤ s → s ≤ t → (ω s).1 ∈ D} =
                ⋂ s, ⋂ (_ : 1 ≤ s), ⋂ (_ : s ≤ t), (fun ω : ℕ → ℕ × A => (ω s).1) ⁻¹' D := by
              ext ω; simp
            rw [this]
            exact MeasurableSet.iInter fun s => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
              (measurable_fst.comp (measurable_pi_apply s)) (MeasurableSet.of_discrete)
          have hPS : ∀ (D : Set ℕ) t, pathMeasure M f.toPolicy i {ω | ∀ s, 1 ≤ s → s ≤ t → (ω s).1 ∈ D} =
              ∑' l, (ev f D)^[t] (δ i) l := by
            intro D t
            have hU : {ω : ℕ → ℕ × A | ∀ s, 1 ≤ s → s ≤ t → (ω s).1 ∈ D} =
                ⋃ l, {ω : ℕ → ℕ × A | (∀ s, 1 ≤ s → s ≤ t → (ω s).1 ∈ D) ∧ (ω t).1 = l} := by
              ext ω; simp
            rw [hU, measure_iUnion]
            · exact tsum_congr fun l => hR1 f D i t l
            · intro a b hab
              exact Set.disjoint_left.mpr fun ω h1 h2 => hab (h1.2.symm.trans h2.2)
            · intro l
              have : {ω : ℕ → ℕ × A | (∀ s, 1 ≤ s → s ≤ t → (ω s).1 ∈ D) ∧ (ω t).1 = l} =
                  {ω : ℕ → ℕ × A | ∀ s, 1 ≤ s → s ≤ t → (ω s).1 ∈ D} ∩ (fun ω : ℕ → ℕ × A => (ω t).1) ⁻¹' {l} := by
                ext ω; simp
              rw [this]
              exact (hSm D t).inter ((measurable_fst.comp (measurable_pi_apply t)) (MeasurableSet.singleton l))
          have hτ : ∀ (B : Set ℕ) (ω : ℕ → ℕ × A) (t : ℕ),
              (t : ℕ∞) < hitTime B ω ↔ ∀ s, 1 ≤ s → s ≤ t → (ω s).1 ∈ Bᶜ := by
            intro B ω t
            rw [← ENat.add_one_le_iff (ENat.coe_ne_top t)]
            unfold hitTime
            rw [le_iInf_iff]
            constructor
            · intro h s hs hst hB
              have h1 := h ⟨s, hs, hB⟩
              have h2 : ((t + 1 : ℕ) : ℕ∞) ≤ (s : ℕ∞) := by exact_mod_cast h1
              have h3 : t + 1 ≤ s := by exact_mod_cast h2
              omega
            · rintro h ⟨s, hs, hB⟩
              show (t : ℕ∞) + 1 ≤ (s : ℕ∞)
              by_contra hc
              have h2 : ¬ ((t + 1 : ℕ) : ℕ∞) ≤ (s : ℕ∞) := by exact_mod_cast hc
              have h3 : ¬ t + 1 ≤ s := by exact_mod_cast h2
              exact h s hs (by omega) hB
          have hcount : ∀ N : ℕ∞, (N : ℝ≥0∞) = ∑' t : ℕ, if (t : ℕ∞) < N then 1 else 0 := by
            intro N
            induction N using ENat.recTopCoe with
            | top =>
              simp only [ENat.coe_lt_top, if_true, ENat.toENNReal_top]
              exact (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
            | coe n =>
              rw [tsum_eq_sum (s := Finset.range n)]
              · rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ≥0∞))]
                · simp
                · intro t ht
                  have : t < n := Finset.mem_range.mp ht
                  simp [this]
              · intro t ht
                have : ¬ t < n := fun h => ht (Finset.mem_range.mpr h)
                simp [this]
          unfold meanHit
          simp_rw [hcount]
          have hmeas : ∀ t : ℕ, MeasurableSet {ω : ℕ → ℕ × A | (t : ℕ∞) < hitTime B ω} := by
            intro t
            have : {ω : ℕ → ℕ × A | (t : ℕ∞) < hitTime B ω} = {ω | ∀ s, 1 ≤ s → s ≤ t → (ω s).1 ∈ Bᶜ} := by
              ext ω; exact hτ B ω t
            rw [this]; exact hSm _ t
          have hind : ∀ t : ℕ, (fun ω : ℕ → ℕ × A => if (t : ℕ∞) < hitTime B ω then (1 : ℝ≥0∞) else 0) =
              {ω : ℕ → ℕ × A | (t : ℕ∞) < hitTime B ω}.indicator 1 := by
            intro t; ext ω; simp [Set.indicator_apply]
          rw [lintegral_tsum (fun t => by rw [hind t]; exact (measurable_one.indicator (hmeas t)).aemeasurable)]
          refine tsum_congr fun t => ?_
          rw [hind t, lintegral_indicator_one (hmeas t), ← hPS]
          congr 1
          ext ω; exact hτ B ω t
        have hR3 : ∀ (f : StationaryPolicy M) (i : ℕ),
            pathMeasure M f.toPolicy i {ω | returnTime i ω = ⊤} =
              ⨅ t, ∑' l, (ev f {i}ᶜ)^[t] (δ i) l := by
          intro f i
          have hSm : ∀ (D : Set ℕ) t, MeasurableSet {ω : ℕ → ℕ × A | ∀ s, 1 ≤ s → s ≤ t → (ω s).1 ∈ D} := by
            intro D t
            have : {ω : ℕ → ℕ × A | ∀ s, 1 ≤ s → s ≤ t → (ω s).1 ∈ D} =
                ⋂ s, ⋂ (_ : 1 ≤ s), ⋂ (_ : s ≤ t), (fun ω : ℕ → ℕ × A => (ω s).1) ⁻¹' D := by
              ext ω; simp
            rw [this]
            exact MeasurableSet.iInter fun s => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
              (measurable_fst.comp (measurable_pi_apply s)) (MeasurableSet.of_discrete)
          have hPS : ∀ (D : Set ℕ) t, pathMeasure M f.toPolicy i {ω | ∀ s, 1 ≤ s → s ≤ t → (ω s).1 ∈ D} =
              ∑' l, (ev f D)^[t] (δ i) l := by
            intro D t
            have hU : {ω : ℕ → ℕ × A | ∀ s, 1 ≤ s → s ≤ t → (ω s).1 ∈ D} =
                ⋃ l, {ω : ℕ → ℕ × A | (∀ s, 1 ≤ s → s ≤ t → (ω s).1 ∈ D) ∧ (ω t).1 = l} := by
              ext ω; simp
            rw [hU, measure_iUnion]
            · exact tsum_congr fun l => hR1 f D i t l
            · intro a b hab
              exact Set.disjoint_left.mpr fun ω h1 h2 => hab (h1.2.symm.trans h2.2)
            · intro l
              have : {ω : ℕ → ℕ × A | (∀ s, 1 ≤ s → s ≤ t → (ω s).1 ∈ D) ∧ (ω t).1 = l} =
                  {ω : ℕ → ℕ × A | ∀ s, 1 ≤ s → s ≤ t → (ω s).1 ∈ D} ∩ (fun ω : ℕ → ℕ × A => (ω t).1) ⁻¹' {l} := by
                ext ω; simp
              rw [this]
              exact (hSm D t).inter ((measurable_fst.comp (measurable_pi_apply t)) (MeasurableSet.singleton l))
          have hτ : ∀ (B : Set ℕ) (ω : ℕ → ℕ × A) (t : ℕ),
              (t : ℕ∞) < hitTime B ω ↔ ∀ s, 1 ≤ s → s ≤ t → (ω s).1 ∈ Bᶜ := by
            intro B ω t
            rw [← ENat.add_one_le_iff (ENat.coe_ne_top t)]
            unfold hitTime
            rw [le_iInf_iff]
            constructor
            · intro h s hs hst hB
              have h1 := h ⟨s, hs, hB⟩
              have h2 : ((t + 1 : ℕ) : ℕ∞) ≤ (s : ℕ∞) := by exact_mod_cast h1
              have h3 : t + 1 ≤ s := by exact_mod_cast h2
              omega
            · rintro h ⟨s, hs, hB⟩
              show (t : ℕ∞) + 1 ≤ (s : ℕ∞)
              by_contra hc
              have h2 : ¬ ((t + 1 : ℕ) : ℕ∞) ≤ (s : ℕ∞) := by exact_mod_cast hc
              have h3 : ¬ t + 1 ≤ s := by exact_mod_cast h2
              exact h s hs (by omega) hB
          have hset : {ω : ℕ → ℕ × A | returnTime i ω = ⊤} =
              ⋂ t : ℕ, {ω : ℕ → ℕ × A | ∀ s, 1 ≤ s → s ≤ t → (ω s).1 ∈ ({i} : Set ℕ)ᶜ} := by
            ext ω
            simp only [Set.mem_setOf_eq, Set.mem_iInter]
            have hrt : returnTime i ω = hitTime {i} ω := rfl
            rw [hrt]
            constructor
            · intro h t; rw [← hτ]; rw [h]; exact ENat.coe_lt_top t
            · intro h
              induction hN : hitTime {i} ω using ENat.recTopCoe with
              | top => rfl
              | coe n =>
                have := (hτ {i} ω n).mpr (h n)
                rw [hN] at this
                exact absurd this (lt_irrefl _)
          rw [hset, Antitone.measure_iInter]
          · exact iInf_congr fun t => hPS _ t
          · intro a b hab ω hω s hs hsa
            exact hω s hs (le_trans hsa hab)
          · intro t; exact (hSm _ t).nullMeasurableSet
          · have hIP : IsProbabilityMeasure (initMeasure f.toPolicy i) := by
              unfold initMeasure
              exact Measure.isProbabilityMeasure_map (by fun_prop)
            have hIPP : IsProbabilityMeasure (pathMeasure M f.toPolicy i) := by
              unfold pathMeasure; infer_instance
            exact ⟨0, measure_ne_top _ _⟩
        -- ===== infrastructure: tightness, continuity, compactness (piece TOPO) =====
        -- ===== infrastructure: tightness, continuity, compactness (piece TOPO) =====
        have hT : ∀ (i T : ℕ) (ε : ℝ≥0∞), 0 < ε → ∃ F : Finset ℕ, ∀ f : StationaryPolicy M,
            ∑' l, (if l ∈ F then 0 else (ev f Set.univ)^[T] (δ i) l) ≤ ε := by
          have hmass : ∀ (μ : Measure ℕ), ∑' l, μ {l} = μ Set.univ := fun μ => by
            rw [← measure_iUnion (fun i j hij => Set.disjoint_singleton.2 hij)
              (fun _ => measurableSet_singleton _), Set.iUnion_of_singleton]
          have hP1 : ∀ k a, ∑' l, M.P (k, a) {l} = 1 := fun k a => by
            rw [hmass, measure_univ]
          have hsplit : ∀ (F : Finset ℕ) (g : ℕ → ℝ≥0∞),
              ∑' k, g k = ∑ k ∈ F, g k + ∑' k, (if k ∈ F then 0 else g k) := by
            intro F g
            have h1 : ∀ k, g k = (if k ∈ F then g k else 0) + (if k ∈ F then 0 else g k) := by
              intro k; split_ifs <;> simp
            rw [tsum_congr h1, ENNReal.tsum_add]
            congr 1
            rw [tsum_eq_sum (s := F) (fun k hk => if_neg hk)]
            exact Finset.sum_congr rfl (fun k hk => if_pos hk)
          have hstep1 : ∀ (f : StationaryPolicy M) (v : ℕ → ℝ≥0∞),
              ∑' l, ev f Set.univ v l = ∑' k, v k := by
            intro f v
            simp only [hev, Set.mem_univ, if_true]
            rw [ENNReal.tsum_comm]
            exact tsum_congr fun k => by rw [ENNReal.tsum_mul_left, hP1, mul_one]
          have hev1 : ∀ (f : StationaryPolicy M) (i T : ℕ), ∑' l, (ev f Set.univ)^[T] (δ i) l = 1 := by
            intro f i T
            induction T with
            | zero => simp only [Function.iterate_zero, id, hδ]; rw [tsum_ite_eq]
            | succ T ih => rw [Function.iterate_succ_apply', hstep1, ih]
          have hOS : ∀ (k : ℕ) (ε : ℝ≥0∞), 0 < ε → ∃ N : ℕ, ∀ a ∈ M.U k,
              ∑' l, (if l ∈ Finset.range N then 0 else M.P (k, a) {l}) ≤ ε := by
            intro k ε hε
            rcases eq_or_ne ε ⊤ with rfl | hεt
            · exact ⟨0, fun _ _ => le_top⟩
            have hr0 : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεt
            have hD := Monotone.tendstoUniformlyOn_of_forall_tendsto (M.U_compact k)
              (F := fun N a => ∑ l ∈ Finset.range N, (M.P (k, a) {l}).toReal) (f := fun _ => (1:ℝ))
              (fun N => continuousOn_finsetSum _ (fun l _ => M.P_cont k l))
              (fun a _ N N' hNN' => Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hNN')
                (fun _ _ _ => ENNReal.toReal_nonneg))
              continuousOn_const
              (fun a _ => by
                have hne : ∑' l, M.P (k, a) {l} ≠ ⊤ := by rw [hP1]; exact ENNReal.one_ne_top
                have hs : HasSum (fun l => (M.P (k, a) {l}).toReal) 1 := by
                  have h1 := (ENNReal.summable_toReal hne).hasSum
                  rwa [← ENNReal.tsum_toReal_eq (fun _ => measure_ne_top _ _), hP1,
                    ENNReal.toReal_one] at h1
                exact hs.tendsto_sum_nat)
            rw [Metric.tendstoUniformlyOn_iff] at hD
            obtain ⟨N, hN⟩ := (hD _ hr0).exists
            refine ⟨N, fun a ha => ?_⟩
            have hNa := hN a ha
            rw [Real.dist_eq, abs_lt] at hNa
            set tail := ∑' l, (if l ∈ Finset.range N then 0 else M.P (k, a) {l}) with htail
            have h1 : (∑ l ∈ Finset.range N, M.P (k, a) {l}) + tail = 1 :=
              (hsplit _ _).symm.trans (hP1 k a)
            have hsr : (∑ l ∈ Finset.range N, M.P (k, a) {l}).toReal =
                ∑ l ∈ Finset.range N, (M.P (k, a) {l}).toReal :=
              ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)
            have hsne : (∑ l ∈ Finset.range N, M.P (k, a) {l}) ≠ ⊤ :=
              ne_top_of_le_ne_top ENNReal.one_ne_top (h1 ▸ le_self_add)
            have htne : tail ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (h1 ▸ le_add_self)
            have h2 : (∑ l ∈ Finset.range N, M.P (k, a) {l}).toReal + tail.toReal = 1 := by
              rw [← ENNReal.toReal_add hsne htne, h1, ENNReal.toReal_one]
            rw [← ENNReal.ofReal_toReal htne, ← ENNReal.ofReal_toReal hεt]
            exact ENNReal.ofReal_le_ofReal (by rw [hsr] at h2; linarith)
          intro i T
          induction T with
          | zero =>
            intro ε hε
            refine ⟨{i}, fun f => ?_⟩
            simp only [Function.iterate_zero, id, hδ]
            have : ∀ l, (if l ∈ ({i} : Finset ℕ) then (0:ℝ≥0∞) else if l = i then 1 else 0) = 0 := by
              intro l; by_cases h : l = i <;> simp [h]
            rw [tsum_congr this, tsum_zero]; exact zero_le
          | succ T ih =>
            intro ε hε
            obtain ⟨F0, hF0⟩ := ih (ε / 2) (ENNReal.half_pos hε.ne')
            choose N hN using fun k => hOS k (ε / 2) (ENNReal.half_pos hε.ne')
            refine ⟨Finset.range (F0.sup N), fun f => ?_⟩
            rw [Function.iterate_succ_apply']
            set u := (ev f Set.univ)^[T] (δ i) with hu
            simp only [hev, Set.mem_univ, if_true]
            have e1 : ∀ l, (if l ∈ Finset.range (F0.sup N) then (0:ℝ≥0∞) else ∑' k, u k * M.P (k, f.1 k) {l})
                = ∑' k, u k * (if l ∈ Finset.range (F0.sup N) then 0 else M.P (k, f.1 k) {l}) := by
              intro l; split_ifs <;> simp
            rw [tsum_congr e1, ENNReal.tsum_comm]
            simp only [ENNReal.tsum_mul_left]
            have hb : ∀ k, u k * ∑' l, (if l ∈ Finset.range (F0.sup N) then 0 else M.P (k, f.1 k) {l})
                ≤ u k * (ε / 2) + (if k ∈ F0 then 0 else u k) := by
              intro k
              by_cases hk : k ∈ F0
              · rw [if_pos hk, add_zero]
                refine mul_le_mul_of_nonneg_left (le_trans ?_ (hN k (f.1 k) (f.2 k))) (zero_le)
                refine ENNReal.tsum_le_tsum fun l => ?_
                by_cases hl : l ∈ Finset.range (N k)
                · rw [if_pos (Finset.range_mono (Finset.le_sup hk) hl), if_pos hl]
                · rw [if_neg hl]; split_ifs <;> simp
              · rw [if_neg hk]
                calc u k * ∑' l, (if l ∈ Finset.range (F0.sup N) then 0 else M.P (k, f.1 k) {l})
                    ≤ u k * 1 := by
                      refine mul_le_mul_of_nonneg_left ?_ (zero_le)
                      rw [← hP1 k (f.1 k)]
                      exact ENNReal.tsum_le_tsum fun l => by split_ifs <;> simp
                  _ ≤ u k * (ε / 2) + u k := by rw [mul_one]; exact le_add_self
            calc ∑' k, u k * ∑' l, (if l ∈ Finset.range (F0.sup N) then 0 else M.P (k, f.1 k) {l})
                ≤ ∑' k, (u k * (ε / 2) + (if k ∈ F0 then 0 else u k)) := ENNReal.tsum_le_tsum hb
              _ = (∑' k, u k) * (ε / 2) + ∑' k, (if k ∈ F0 then 0 else u k) := by
                rw [ENNReal.tsum_add, ENNReal.tsum_mul_right]
              _ ≤ 1 * (ε / 2) + ε / 2 := by
                rw [hu, hev1]; exact add_le_add le_rfl (hF0 f)
              _ = ε := by rw [one_mul, ENNReal.add_halves]
        have hC : ∀ (fs : ℕ → StationaryPolicy M) (f : StationaryPolicy M), PolicyTendsto M fs f →
            ∀ (D : Set ℕ) (T i l : ℕ),
              Tendsto (fun n => (ev (fs n) D)^[T] (δ i) l) atTop (𝓝 ((ev f D)^[T] (δ i) l)) := by
          intro fs f hfs D T i
          have hmass : ∀ (μ : Measure ℕ), ∑' l, μ {l} = μ Set.univ := fun μ => by
            rw [← measure_iUnion (fun i j hij => Set.disjoint_singleton.2 hij)
              (fun _ => measurableSet_singleton _), Set.iUnion_of_singleton]
          have hP1 : ∀ k a, ∑' l, M.P (k, a) {l} = 1 := fun k a => by
            rw [hmass, measure_univ]
          have hsplit : ∀ (F : Finset ℕ) (g : ℕ → ℝ≥0∞),
              ∑' k, g k = ∑ k ∈ F, g k + ∑' k, (if k ∈ F then 0 else g k) := by
            intro F g
            have h1 : ∀ k, g k = (if k ∈ F then g k else 0) + (if k ∈ F then 0 else g k) := by
              intro k; split_ifs <;> simp
            rw [tsum_congr h1, ENNReal.tsum_add]
            congr 1
            rw [tsum_eq_sum (s := F) (fun k hk => if_neg hk)]
            exact Finset.sum_congr rfl (fun k hk => if_pos hk)
          have hstep1 : ∀ (g : StationaryPolicy M) (v : ℕ → ℝ≥0∞),
              ∑' l, ev g Set.univ v l = ∑' k, v k := by
            intro g v
            simp only [hev, Set.mem_univ, if_true]
            rw [ENNReal.tsum_comm]
            exact tsum_congr fun k => by rw [ENNReal.tsum_mul_left, hP1, mul_one]
          have hev1 : ∀ (g : StationaryPolicy M) (T : ℕ), ∑' l, (ev g Set.univ)^[T] (δ i) l = 1 := by
            intro g T
            induction T with
            | zero => simp only [Function.iterate_zero, id, hδ]; rw [tsum_ite_eq]
            | succ T ih => rw [Function.iterate_succ_apply', hstep1, ih]
          have hu1 : ∀ (g : StationaryPolicy M) (T l : ℕ), (ev g Set.univ)^[T] (δ i) l ≤ 1 := by
            intro g T l
            rw [← hev1 g T]; exact ENNReal.le_tsum l
          have hdom : ∀ (g : StationaryPolicy M) (T l : ℕ),
              (ev g D)^[T] (δ i) l ≤ (ev g Set.univ)^[T] (δ i) l := by
            intro g T
            induction T with
            | zero => intro l; exact le_rfl
            | succ T ih =>
              intro l
              rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hev, hev]
              split_ifs with h1 h2
              · exact ENNReal.tsum_le_tsum fun k => mul_le_mul_of_nonneg_right (ih k) zero_le
              · exact absurd (Set.mem_univ l) h2
              · exact zero_le
              · exact zero_le
          have hp : ∀ k l, Tendsto (fun n => M.P (k, (fs n).1 k) {l}) atTop (𝓝 (M.P (k, f.1 k) {l})) := by
            intro k l
            have h1 : Tendsto (fun n => (fs n).1 k) atTop (𝓝[M.U k] (f.1 k)) :=
              tendsto_nhdsWithin_iff.2 ⟨hfs k, Eventually.of_forall fun n => (fs n).2 k⟩
            have h2 := ((M.P_cont k l) (f.1 k) (f.2 k)).tendsto.comp h1
            have h3 := ENNReal.tendsto_ofReal h2
            simp only [Function.comp_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at h3
            exact h3
          have hL : ∀ (a : ℕ → ℕ → ℝ≥0∞) (b : ℕ → ℝ≥0∞),
              (∀ k, Tendsto (fun n => a n k) atTop (𝓝 (b k))) → ∑' k, b k ≠ ⊤ →
              (∀ ε : ℝ≥0∞, 0 < ε → ∃ F : Finset ℕ, ∀ n, ∑' k, (if k ∈ F then 0 else a n k) ≤ ε) →
              Tendsto (fun n => ∑' k, a n k) atTop (𝓝 (∑' k, b k)) := by
            intro a b ha hb htail
            rw [tendsto_order]
            constructor
            · intro c hc
              obtain ⟨G, hG⟩ : ∃ G : Finset ℕ, c < ∑ k ∈ G, b k := by
                have : c < ⨆ G : Finset ℕ, ∑ k ∈ G, b k := by rwa [← ENNReal.tsum_eq_iSup_sum]
                exact lt_iSup_iff.1 this
              have hfin : Tendsto (fun n => ∑ k ∈ G, a n k) atTop (𝓝 (∑ k ∈ G, b k)) :=
                tendsto_finsetSum G (fun k _ => ha k)
              filter_upwards [hfin.eventually (lt_mem_nhds hG)] with n hn
              exact hn.trans_le (ENNReal.sum_le_tsum G)
            · intro c hc
              obtain ⟨r, hr0, hrc⟩ := ENNReal.lt_iff_exists_add_pos_lt.1 hc
              set ε : ℝ≥0∞ := (r : ℝ≥0∞) / 2 with hε
              have hε0 : 0 < ε := ENNReal.half_pos (by exact_mod_cast hr0.ne')
              have hεt : ε ≠ ⊤ := ENNReal.div_ne_top ENNReal.coe_ne_top (by norm_num)
              have hεε : ε + ε = r := ENNReal.add_halves _
              obtain ⟨F, hF⟩ := htail ε hε0
              have hfin : Tendsto (fun n => ∑ k ∈ F, a n k) atTop (𝓝 (∑ k ∈ F, b k)) :=
                tendsto_finsetSum F (fun k _ => ha k)
              have hlt : ∑ k ∈ F, b k < ∑' k, b k + ε :=
                lt_of_le_of_lt (ENNReal.sum_le_tsum F) (ENNReal.lt_add_right hb hε0.ne')
              filter_upwards [hfin.eventually (gt_mem_nhds hlt)] with n hn
              calc ∑' k, a n k = ∑ k ∈ F, a n k + ∑' k, (if k ∈ F then 0 else a n k) := hsplit F _
                _ ≤ ∑ k ∈ F, a n k + ε := add_le_add le_rfl (hF n)
                _ < ∑' k, b k + ε + ε := ENNReal.add_lt_add_right hεt hn
                _ = ∑' k, b k + r := by rw [add_assoc, hεε]
                _ < c := hrc
          induction T with
          | zero => intro l; exact tendsto_const_nhds
          | succ T ih =>
            intro l
            simp only [Function.iterate_succ_apply', hev]
            split_ifs with hl
            · apply hL
              · intro k
                exact ENNReal.Tendsto.mul (ih k) (Or.inr (measure_ne_top _ _)) (hp k l)
                  (Or.inr (ne_top_of_le_ne_top ENNReal.one_ne_top
                    ((hdom f T k).trans (hu1 f T k))))
              · refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
                rw [← hev1 f T]
                refine ENNReal.tsum_le_tsum fun k => ?_
                calc (ev f D)^[T] (δ i) k * M.P (k, f.1 k) {l} ≤ (ev f D)^[T] (δ i) k * 1 :=
                      mul_le_mul_of_nonneg_left prob_le_one zero_le
                  _ ≤ _ := by rw [mul_one]; exact hdom f T k
              · intro ε hε
                obtain ⟨F, hF⟩ := hT i T ε hε
                refine ⟨F, fun n => le_trans (ENNReal.tsum_le_tsum fun k => ?_) (hF (fs n))⟩
                split_ifs
                · exact le_rfl
                · calc (ev (fs n) D)^[T] (δ i) k * M.P (k, (fs n).1 k) {l}
                      ≤ (ev (fs n) D)^[T] (δ i) k * 1 := mul_le_mul_of_nonneg_left prob_le_one zero_le
                    _ ≤ _ := by rw [mul_one]; exact hdom (fs n) T k
            · exact tendsto_const_nhds
        have hK : ∀ fs : ℕ → StationaryPolicy M, ∃ (f : StationaryPolicy M) (φ : ℕ → ℕ),
            StrictMono φ ∧ PolicyTendsto M (fs ∘ φ) f := by
          intro fs
          have hKc : IsCompact (Set.pi Set.univ M.U) := isCompact_univ_pi M.U_compact
          obtain ⟨g, hg, φ, hφ, hlim⟩ := hKc.tendsto_subseq (x := fun n => (fs n).1)
            (fun n => fun i _ => (fs n).2 i)
          refine ⟨⟨g, fun i => hg i (Set.mem_univ i)⟩, φ, hφ, fun k => ?_⟩
          exact (continuous_apply k).continuousAt.tendsto.comp hlim
        -- ===== implications =====
        have h53_51 : Assumption53 M → Assumption51 M := by
          clear hR1 hR3 hT hC hK
          rintro ⟨⟨B, n, hn, α, hα, hB⟩, hinv⟩
          refine ⟨⟨(B : Set ℕ), B.finite_toSet, n / α + 1, by positivity, ?_⟩, hinv⟩
          intro f i
          clear hinv
          -- one-step linearity
          have hlin1 : ∀ D (v : ℕ → ℝ≥0∞) l, ev f D v l = ∑' k, v k * ev f D (δ k) l := by
            intro D v l
            by_cases hl : l ∈ D
            · simp only [hev, if_pos hl, hδ, ite_mul, one_mul, zero_mul, tsum_ite_eq]
            · simp only [hev, if_neg hl, mul_zero, tsum_zero]
          have hlin : ∀ D (v : ℕ → ℝ≥0∞) (t l : ℕ),
              (ev f D)^[t] v l = ∑' k, v k * (ev f D)^[t] (δ k) l := by
            intro D v t
            induction t with
            | zero =>
              intro l
              simp only [Function.iterate_zero, id, hδ, mul_ite, mul_one, mul_zero]
              rw [tsum_eq_single l (fun k hk => if_neg (Ne.symm hk)), if_pos rfl]
            | succ t ih =>
              intro l
              rw [Function.iterate_succ_apply', hlin1]
              simp_rw [ih]
              rw [show (∑' m, (∑' k, v k * (ev f D)^[t] (δ k) m) * ev f D (δ m) l) =
                  ∑' m, ∑' k, v k * ((ev f D)^[t] (δ k) m * ev f D (δ m) l) by
                congr 1; funext m; rw [← ENNReal.tsum_mul_right]; congr 1; funext k; ring]
              rw [ENNReal.tsum_comm]
              congr 1; funext k
              rw [ENNReal.tsum_mul_left, Function.iterate_succ_apply', hlin1 D ((ev f D)^[t] (δ k)) l]
          -- mass bounds
          have hmass1 : ∀ D (v : ℕ → ℝ≥0∞), ∑' l, ev f D v l ≤ ∑' k, v k := by
            intro D v
            calc ∑' l, ev f D v l ≤ ∑' l, ∑' k, v k * M.P (k, f.1 k) {l} := by
                  refine ENNReal.tsum_le_tsum fun l => ?_
                  rw [hev]; split_ifs
                  · exact le_rfl
                  · exact bot_le
              _ = ∑' k, v k := by
                  rw [ENNReal.tsum_comm]; congr 1; funext k
                  rw [ENNReal.tsum_mul_left]
                  have := Measure.tsum_indicator_apply_singleton (M.P (k, f.1 k)) Set.univ MeasurableSet.univ
                  rw [Set.indicator_univ] at this
                  rw [this, measure_univ, mul_one]
          have hmassU : ∀ (v : ℕ → ℝ≥0∞), ∑' l, ev f Set.univ v l = ∑' k, v k := by
            intro v
            simp only [hev, Set.mem_univ, if_true]
            rw [ENNReal.tsum_comm]; congr 1; funext k
            rw [ENNReal.tsum_mul_left]
            have := Measure.tsum_indicator_apply_singleton (M.P (k, f.1 k)) Set.univ MeasurableSet.univ
            rw [Set.indicator_univ] at this
            rw [this, measure_univ, mul_one]
          have hδsum : ∀ k, ∑' l, δ k l = 1 := by
            intro k; simp only [hδ]; exact tsum_ite_eq k 1
          have hmU : ∀ t k, ∑' l, (ev f Set.univ)^[t] (δ k) l = 1 := by
            intro t k
            induction t with
            | zero => exact hδsum k
            | succ t ih => rw [Function.iterate_succ_apply', hmassU, ih]
          have hmD : ∀ D t k, ∑' l, (ev f D)^[t] (δ k) l ≤ 1 := by
            intro D t k
            induction t with
            | zero => exact (hδsum k).le
            | succ t ih => rw [Function.iterate_succ_apply']; exact (hmass1 D _).trans ih
          have hmono : ∀ D t k l, (ev f D)^[t] (δ k) l ≤ (ev f Set.univ)^[t] (δ k) l := by
            intro D t k
            induction t with
            | zero => intro l; exact le_rfl
            | succ t ih =>
              intro l
              rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hev, hev, if_pos (Set.mem_univ l)]
              split_ifs
              · exact ENNReal.tsum_le_tsum fun m => by gcongr; exact ih m
              · exact bot_le
          -- Doeblin bound in ENNReal
          set a : ℝ≥0∞ := ENNReal.ofReal α with ha_def
          have hDoe : ∀ k, a ≤ ∑ j ∈ B, (ev f Set.univ)^[n] (δ k) j := by
            intro k
            have hne : ∀ j, (ev f Set.univ)^[n] (δ k) j ≠ ⊤ := fun j =>
              ne_top_of_le_ne_top ENNReal.one_ne_top ((ENNReal.le_tsum j).trans (hmU n k).le)
            have h1 := hB f k
            simp only [hR0] at h1
            rw [← ENNReal.toReal_sum (fun j _ => hne j)] at h1
            rw [ha_def, ENNReal.ofReal_le_iff_le_toReal (ENNReal.sum_ne_top.2 fun j _ => hne j)]
            exact h1
          have ha1 : a ≤ 1 := (hDoe i).trans ((ENNReal.sum_le_tsum B).trans (hmU n i).le)
          have hA : ∀ k, ∑' l, (ev f (↑B)ᶜ)^[n] (δ k) l ≤ 1 - a := by
            intro k
            have hsupp : ∀ l ∈ B, (ev f (↑B)ᶜ)^[n] (δ k) l = 0 := by
              intro l hl
              obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
              rw [Function.iterate_succ_apply', hev, if_neg (by simpa using hl)]
            have hsplit : ∑' l, (ev f Set.univ)^[n] (δ k) l =
                ∑' l, (if l ∈ B then 0 else (ev f Set.univ)^[n] (δ k) l) +
                  ∑ j ∈ B, (ev f Set.univ)^[n] (δ k) j := by
              have e : ∑' l, (if l ∈ B then (ev f Set.univ)^[n] (δ k) l else 0) =
                  ∑ j ∈ B, (ev f Set.univ)^[n] (δ k) j := by
                rw [tsum_eq_sum (s := B) (fun b hb => if_neg hb)]
                exact Finset.sum_congr rfl (fun j hj => if_pos hj)
              rw [← e, ← ENNReal.tsum_add]
              congr 1; funext l; split_ifs <;> simp
            rw [hmU] at hsplit
            have h2 : ∑' l, (if l ∈ B then 0 else (ev f Set.univ)^[n] (δ k) l) ≤ 1 - a := by
              have hne : ∑ j ∈ B, (ev f Set.univ)^[n] (δ k) j ≠ ⊤ :=
                ne_top_of_le_ne_top ENNReal.one_ne_top (by rw [hsplit]; exact le_add_self)
              rw [ENNReal.eq_sub_of_add_eq hne hsplit.symm]
              exact tsub_le_tsub_left (hDoe k) 1
            refine le_trans (ENNReal.tsum_le_tsum fun l => ?_) h2
            by_cases hl : l ∈ B
            · rw [hsupp l hl, if_pos hl]
            · rw [if_neg hl]; exact hmono _ _ _ _
          -- geometric decay
          set m : ℕ → ℝ≥0∞ := fun t => ∑' l, (ev f (↑B)ᶜ)^[t] (δ i) l with hm_def
          have hstep : ∀ t, m (n + t) ≤ (1 - a) * m t := by
            intro t
            simp only [hm_def]
            simp_rw [Function.iterate_add_apply]
            simp_rw [hlin (↑B)ᶜ ((ev f (↑B)ᶜ)^[t] (δ i)) n]
            rw [ENNReal.tsum_comm, ← ENNReal.tsum_mul_left]
            refine ENNReal.tsum_le_tsum fun k => ?_
            rw [ENNReal.tsum_mul_left, mul_comm]
            gcongr; exact hA k
          have hgeo : ∀ q r, m (q * n + r) ≤ (1 - a) ^ q := by
            intro q
            induction q with
            | zero => intro r; simpa [hm_def] using hmD _ r i
            | succ q ih =>
              intro r
              rw [show (q + 1) * n + r = n + (q * n + r) by ring, pow_succ']
              exact (hstep _).trans (by gcongr; exact ih r)
          have hblock : ∀ N, ∑ t ∈ Finset.range (n * N), m t ≤ n * ∑ q ∈ Finset.range N, (1 - a) ^ q := by
            intro N
            induction N with
            | zero => simp
            | succ N ih =>
              rw [show n * (N + 1) = n * N + n by ring, Finset.sum_range_add, Finset.sum_range_succ, mul_add]
              gcongr
              calc ∑ x ∈ Finset.range n, m (n * N + x) ≤ ∑ x ∈ Finset.range n, (1 - a) ^ N :=
                    Finset.sum_le_sum fun x _ => by rw [mul_comm]; exact hgeo N x
                _ = n * (1 - a) ^ N := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have hfin : meanHit M f (↑B) i ≤ n * a⁻¹ := by
            rw [hR2, ENNReal.tsum_eq_iSup_nat]
            refine iSup_le fun N => ?_
            calc ∑ t ∈ Finset.range N, m t ≤ ∑ t ∈ Finset.range (n * N), m t :=
                  Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_mul_of_pos_left N hn))
              _ ≤ n * ∑ q ∈ Finset.range N, (1 - a) ^ q := hblock N
              _ ≤ n * ∑' q, (1 - a) ^ q := by gcongr; exact ENNReal.sum_le_tsum _
              _ = n * a⁻¹ := by rw [ENNReal.tsum_geometric, ENNReal.sub_sub_cancel ENNReal.one_ne_top ha1]
          refine lt_of_le_of_lt hfin ?_
          rw [ha_def, ← ENNReal.ofReal_natCast, ← div_eq_mul_inv, ← ENNReal.ofReal_div_of_pos hα]
          exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (lt_add_one _)
        have h54_51 : Assumption54 M → Assumption51 M := by
          clear hR1 hR2 hR3 hC hK
          intro h54
          apply h53_51
          obtain ⟨n, hn, α, hα, hsc⟩ := h54
          clear h53_51
          have hmU : ∀ (f : StationaryPolicy M) t k, ∑' l, (ev f Set.univ)^[t] (δ k) l = 1 := by
            intro f t k
            induction t with
            | zero => simp only [Function.iterate_zero, id, hδ]; exact tsum_ite_eq k 1
            | succ t ih =>
              rw [Function.iterate_succ_apply', ← ih]
              simp only [hev, Set.mem_univ, if_true]
              rw [ENNReal.tsum_comm]; congr 1; funext k
              rw [ENNReal.tsum_mul_left]
              have := Measure.tsum_indicator_apply_singleton (M.P (k, f.1 k)) Set.univ MeasurableSet.univ
              rw [Set.indicator_univ] at this
              rw [this, measure_univ, mul_one]
          have hne : ∀ (f : StationaryPolicy M) t k j, (ev f Set.univ)^[t] (δ k) j ≠ ⊤ := fun f t k j =>
            ne_top_of_le_ne_top ENNReal.one_ne_top ((ENNReal.le_tsum j).trans (hmU f t k).le)
          refine ⟨?_, ?_⟩
          · obtain ⟨F, hF⟩ := hT 0 n (ENNReal.ofReal (α / 2)) (ENNReal.ofReal_pos.2 (half_pos hα))
            refine ⟨F, n, hn, α / 2, half_pos hα, fun f i => ?_⟩
            have h1 := hsc f i 0
            have e : ∀ j, min (nstep M f n i j) (nstep M f n 0 j) =
                (min ((ev f Set.univ)^[n] (δ i) j) ((ev f Set.univ)^[n] (δ 0) j)).toReal := fun j => by
              rw [hR0, hR0, ENNReal.toReal_min (hne f n i j) (hne f n 0 j)]
            simp only [e] at h1
            rw [← ENNReal.tsum_toReal_eq (fun j => ne_top_of_le_ne_top (hne f n i j) (min_le_left _ _))] at h1
            have h2 := ENNReal.ofReal_le_of_le_toReal h1
            have h3 : ∑' j, min ((ev f Set.univ)^[n] (δ i) j) ((ev f Set.univ)^[n] (δ 0) j) ≤
                ∑ j ∈ F, (ev f Set.univ)^[n] (δ i) j + ENNReal.ofReal (α / 2) := by
              calc _ ≤ ∑' j, ((if j ∈ F then (ev f Set.univ)^[n] (δ i) j else 0) +
                    (if j ∈ F then 0 else (ev f Set.univ)^[n] (δ 0) j)) := by
                    refine ENNReal.tsum_le_tsum fun j => ?_
                    split_ifs
                    · rw [add_zero]; exact min_le_left _ _
                    · rw [zero_add]; exact min_le_right _ _
                _ = ∑ j ∈ F, (ev f Set.univ)^[n] (δ i) j +
                    ∑' j, (if j ∈ F then 0 else (ev f Set.univ)^[n] (δ 0) j) := by
                    rw [ENNReal.tsum_add, tsum_eq_sum (s := F) (fun b hb => if_neg hb)]
                    congr 1
                    exact Finset.sum_congr rfl (fun j hj => if_pos hj)
                _ ≤ _ := by gcongr; exact hF f
            have h4 : ENNReal.ofReal α = ENNReal.ofReal (α / 2) + ENNReal.ofReal (α / 2) := by
              rw [← ENNReal.ofReal_add (half_pos hα).le (half_pos hα).le, add_halves]
            rw [h4] at h2
            have h5 := ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top (h2.trans h3)
            simp only [hR0]
            rw [← ENNReal.toReal_sum (fun j _ => hne f n i j)]
            exact (ENNReal.ofReal_le_iff_le_toReal (ENNReal.sum_ne_top.2 fun j _ => hne f n i j)).1 h5
          · intro f C D ⟨⟨i1, hi1⟩, hC⟩ ⟨⟨i2, hi2⟩, hD⟩ hdisj
            have hsupp : ∀ (C : Set ℕ), (∀ k ∈ C, M.P (k, f.1 k) C = 1) → ∀ k ∈ C, ∀ t, ∀ l ∉ C,
                (ev f Set.univ)^[t] (δ k) l = 0 := by
              intro C hC k hk t
              induction t with
              | zero =>
                intro l hl
                simp only [Function.iterate_zero, id, hδ]
                exact if_neg (fun h : l = k => hl (h ▸ hk))
              | succ t ih =>
                intro l hl
                rw [Function.iterate_succ_apply', hev, if_pos (Set.mem_univ l)]
                refine ENNReal.tsum_eq_zero.2 fun m => ?_
                by_cases hm : m ∈ C
                · have h0 : M.P (m, f.1 m) Cᶜ = 0 := by
                    rw [prob_compl_eq_zero_iff (MeasurableSet.of_discrete)]; exact hC m hm
                  rw [measure_mono_null (Set.singleton_subset_iff.2 hl) h0, mul_zero]
                · rw [ih m hm, zero_mul]
            have h1 := hsc f i1 i2
            have h0 : ∀ j, min (nstep M f n i1 j) (nstep M f n i2 j) = 0 := by
              intro j
              rw [hR0, hR0]
              by_cases hj : j ∈ C
              · have : j ∉ D := Set.disjoint_left.1 hdisj hj
                rw [hsupp D hD i2 hi2 n j this, ENNReal.toReal_zero]
                exact min_eq_right ENNReal.toReal_nonneg
              · rw [hsupp C hC i1 hi1 n j hj, ENNReal.toReal_zero]
                exact min_eq_left ENNReal.toReal_nonneg
            simp only [h0, tsum_zero] at h1
            linarith
        have h55_51 : Assumption55 M → Assumption51 M := by
          clear hR1 hR2 hR3 hC hK h54_51
          intro h55
          apply h53_51
          obtain ⟨n, hn, ρ, hρ, hη⟩ := h55
          clear h53_51
          have hmU : ∀ (f : StationaryPolicy M) t k, ∑' l, (ev f Set.univ)^[t] (δ k) l = 1 := by
            intro f t k
            induction t with
            | zero => simp only [Function.iterate_zero, id, hδ]; exact tsum_ite_eq k 1
            | succ t ih =>
              rw [Function.iterate_succ_apply', ← ih]
              simp only [hev, Set.mem_univ, if_true]
              rw [ENNReal.tsum_comm]; congr 1; funext k
              rw [ENNReal.tsum_mul_left]
              have := Measure.tsum_indicator_apply_singleton (M.P (k, f.1 k)) Set.univ MeasurableSet.univ
              rw [Set.indicator_univ] at this
              rw [this, measure_univ, mul_one]
          have hne : ∀ (f : StationaryPolicy M) t k j, (ev f Set.univ)^[t] (δ k) j ≠ ⊤ := fun f t k j =>
            ne_top_of_le_ne_top ENNReal.one_ne_top ((ENNReal.le_tsum j).trans (hmU f t k).le)
          have hsumm : ∀ (f : StationaryPolicy M) t k, Summable (fun j => nstep M f t k j) := by
            intro f t k
            simp only [hR0]
            exact ENNReal.summable_toReal (by rw [hmU]; exact ENNReal.one_ne_top)
          have hsum1 : ∀ (f : StationaryPolicy M) t k, ∑' j, nstep M f t k j = 1 := by
            intro f t k
            simp only [hR0]
            rw [← ENNReal.tsum_toReal_eq (hne f t k), hmU, ENNReal.toReal_one]
          -- some policy exists
          let f0 : StationaryPolicy M := ⟨fun i => (M.U_nonempty i).some, fun i => (M.U_nonempty i).some_mem⟩
          -- ρ ≤ 1
          have hρ1 : ρ ≤ 1 := by
            obtain ⟨η, -, -, hb⟩ := hη f0
            have h := hb 0 n hn
            rw [Nat.div_self (by omega), pow_one] at h
            have : 0 ≤ ∑' j, |nstep M f0 n 0 j - η j| := tsum_nonneg fun j => abs_nonneg _
            linarith
          obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / 8 by norm_num)
            (show 1 - ρ < 1 by linarith)
          set m := n * (k + 1) with hm_def
          have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
          have hmn : m / n = k + 1 := Nat.mul_div_cancel_left _ (by omega)
          have hpow : (1 - ρ) ^ (k + 1) ≤ (1 - ρ) ^ k :=
            pow_le_pow_of_le_one (by linarith) (by linarith) (Nat.le_succ k)
          -- ℓ1 closeness
          have hclose : ∀ f : StationaryPolicy M, ∃ η : ℕ → ℝ, Summable η ∧ ∀ i,
              Summable (fun j => |nstep M f m i j - η j|) ∧ ∑' j, |nstep M f m i j - η j| ≤ 1 / 4 := by
            intro f
            obtain ⟨η, hη0, hη1, hb⟩ := hη f
            refine ⟨η, hη1.summable, fun i => ⟨?_, ?_⟩⟩
            · refine Summable.of_nonneg_of_le (fun j => abs_nonneg _) (fun j => ?_)
                ((hsumm f m i).add hη1.summable)
              have h1 : 0 ≤ nstep M f m i j := by rw [hR0]; exact ENNReal.toReal_nonneg
              rw [abs_le]; constructor <;> linarith [hη0 j]
            · have := hb i m hm1
              rw [hmn] at this
              linarith
          have hdist : ∀ (f : StationaryPolicy M) i i', Summable (fun j => |nstep M f m i j - nstep M f m i' j|) ∧
              ∑' j, |nstep M f m i j - nstep M f m i' j| ≤ 1 / 2 := by
            intro f i i'
            obtain ⟨η, -, hc⟩ := hclose f
            obtain ⟨hs1, hb1⟩ := hc i
            obtain ⟨hs2, hb2⟩ := hc i'
            have hle : ∀ j, |nstep M f m i j - nstep M f m i' j| ≤
                |nstep M f m i j - η j| + |nstep M f m i' j - η j| := fun j => by
              rw [abs_sub_comm (nstep M f m i' j)]; exact abs_sub_le _ _ _
            have hs : Summable (fun j => |nstep M f m i j - nstep M f m i' j|) :=
              Summable.of_nonneg_of_le (fun j => abs_nonneg _) hle (hs1.add hs2)
            refine ⟨hs, ?_⟩
            calc _ ≤ ∑' j, (|nstep M f m i j - η j| + |nstep M f m i' j - η j|) :=
                  hs.tsum_le_tsum hle (hs1.add hs2)
              _ = _ := hs1.tsum_add hs2
              _ ≤ 1 / 2 := by linarith
          refine ⟨?_, ?_⟩
          · obtain ⟨F, hF⟩ := hT 0 m (ENNReal.ofReal (1 / 8)) (ENNReal.ofReal_pos.2 (by norm_num))
            refine ⟨F, m, hm1, 3 / 8, by norm_num, fun f i => ?_⟩
            -- mass of row 0 on F
            have h0F : 7 / 8 ≤ ∑ j ∈ F, nstep M f m 0 j := by
              have hsplit : ∑' l, (ev f Set.univ)^[m] (δ 0) l =
                  ∑' l, (if l ∈ F then 0 else (ev f Set.univ)^[m] (δ 0) l) +
                    ∑ j ∈ F, (ev f Set.univ)^[m] (δ 0) j := by
                have e : ∑' l, (if l ∈ F then (ev f Set.univ)^[m] (δ 0) l else 0) =
                    ∑ j ∈ F, (ev f Set.univ)^[m] (δ 0) j := by
                  rw [tsum_eq_sum (s := F) (fun b hb => if_neg hb)]
                  exact Finset.sum_congr rfl (fun j hj => if_pos hj)
                rw [← e, ← ENNReal.tsum_add]
                congr 1; funext l; split_ifs <;> simp
              rw [hmU] at hsplit
              have hle : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 / 8) + ∑ j ∈ F, (ev f Set.univ)^[m] (δ 0) j := by
                rw [hsplit]; gcongr; exact hF f
              have hS : ∑ j ∈ F, (ev f Set.univ)^[m] (δ 0) j ≠ ⊤ := ENNReal.sum_ne_top.2 fun j _ => hne f m 0 j
              have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, hS⟩) hle
              rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hS, ENNReal.toReal_ofReal (by norm_num),
                ENNReal.toReal_one, ENNReal.toReal_sum (fun j _ => hne f m 0 j)] at h2
              simp only [hR0]
              linarith
            obtain ⟨hs, hb⟩ := hdist f i 0
            have h1 : ∑ j ∈ F, nstep M f m 0 j ≤
                ∑ j ∈ F, nstep M f m i j + ∑ j ∈ F, |nstep M f m i j - nstep M f m 0 j| := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_le_sum fun j _ => ?_
              have := neg_abs_le (nstep M f m i j - nstep M f m 0 j)
              linarith
            have h2 : ∑ j ∈ F, |nstep M f m i j - nstep M f m 0 j| ≤
                ∑' j, |nstep M f m i j - nstep M f m 0 j| :=
              hs.sum_le_tsum F (fun j _ => abs_nonneg _)
            linarith
          · intro f C D ⟨⟨i1, hi1⟩, hC⟩ ⟨⟨i2, hi2⟩, hD⟩ hdisj
            have hsupp : ∀ (C : Set ℕ), (∀ k ∈ C, M.P (k, f.1 k) C = 1) → ∀ k ∈ C, ∀ t, ∀ l ∉ C,
                (ev f Set.univ)^[t] (δ k) l = 0 := by
              intro C hC k hk t
              induction t with
              | zero =>
                intro l hl
                simp only [Function.iterate_zero, id, hδ]
                exact if_neg (fun h : l = k => hl (h ▸ hk))
              | succ t ih =>
                intro l hl
                rw [Function.iterate_succ_apply', hev, if_pos (Set.mem_univ l)]
                refine ENNReal.tsum_eq_zero.2 fun m => ?_
                by_cases hm : m ∈ C
                · have h0 : M.P (m, f.1 m) Cᶜ = 0 := by
                    rw [prob_compl_eq_zero_iff (MeasurableSet.of_discrete)]; exact hC m hm
                  rw [measure_mono_null (Set.singleton_subset_iff.2 hl) h0, mul_zero]
                · rw [ih m hm, zero_mul]
            obtain ⟨hs, hb⟩ := hdist f i1 i2
            have heq : ∀ j, |nstep M f m i1 j - nstep M f m i2 j| = nstep M f m i1 j + nstep M f m i2 j := by
              intro j
              have p1 : 0 ≤ nstep M f m i1 j := by rw [hR0]; exact ENNReal.toReal_nonneg
              have p2 : 0 ≤ nstep M f m i2 j := by rw [hR0]; exact ENNReal.toReal_nonneg
              by_cases hj : j ∈ C
              · have : j ∉ D := Set.disjoint_left.1 hdisj hj
                have z : nstep M f m i2 j = 0 := by
                  rw [hR0, hsupp D hD i2 hi2 m j this, ENNReal.toReal_zero]
                rw [z, sub_zero, add_zero, abs_of_nonneg p1]
              · have z : nstep M f m i1 j = 0 := by
                  rw [hR0, hsupp C hC i1 hi1 m j hj, ENNReal.toReal_zero]
                rw [z, zero_sub, zero_add, abs_neg, abs_of_nonneg p2]
            simp only [heq] at hb
            rw [(hsumm f m i1).tsum_add (hsumm f m i2), hsum1, hsum1] at hb
            linarith
        have h51_53 : Assumption51 M → Assumption53 M := by
          clear hR1 hR3 hC hK h53_51 h54_51 h55_51
          rintro ⟨⟨B, hBfin, K, hK0, hKB⟩, hinv⟩
          have hmass : ∀ (f : StationaryPolicy M) (v : ℕ → ℝ≥0∞),
              ∑' l, ev f Set.univ v l = ∑' k, v k := by
            intro f v
            simp only [hev, Set.mem_univ, if_true]
            rw [ENNReal.tsum_comm]
            congr 1; funext k
            rw [ENNReal.tsum_mul_left]
            have h1 := Measure.tsum_indicator_apply_singleton (M.P (k, f.1 k)) Set.univ MeasurableSet.univ
            simp only [Set.indicator_univ, measure_univ] at h1
            rw [h1, mul_one]
          have hmassIt : ∀ (f : StationaryPolicy M) (t : ℕ) (v : ℕ → ℝ≥0∞),
              ∑' l, (ev f Set.univ)^[t] v l = ∑' k, v k := by
            intro f t
            induction t with
            | zero => intro v; rfl
            | succ t ih => intro v; rw [Function.iterate_succ_apply', hmass, ih]
          have hδm : ∀ i, ∑' k, δ i k = 1 := by intro i; simp [hδ]
          have hadd1 : ∀ (f : StationaryPolicy M) (D : Set ℕ) (v w : ℕ → ℝ≥0∞),
              ev f D (v + w) = ev f D v + ev f D w := by
            intro f D v w; funext l
            simp only [hev, Pi.add_apply]
            split_ifs
            · simp only [add_mul]; exact ENNReal.tsum_add
            · simp
          have hadd : ∀ (f : StationaryPolicy M) (D : Set ℕ) (t : ℕ) (v w : ℕ → ℝ≥0∞),
              (ev f D)^[t] (v + w) = (ev f D)^[t] v + (ev f D)^[t] w := by
            intro f D t
            induction t with
            | zero => intro v w; rfl
            | succ t ih =>
              intro v w
              rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
                Function.iterate_succ_apply', ih, hadd1]
          obtain ⟨E, hE⟩ : ∃ E : StationaryPolicy M → (ℕ → ℝ≥0∞) → (ℕ → ℝ≥0∞),
              ∀ f v l, E f v l = if l ∈ B then ∑' k, v k * M.P (k, f.1 k) {l} else 0 :=
            ⟨fun f v l => if l ∈ B then ∑' k, v k * M.P (k, f.1 k) {l} else 0, fun _ _ _ => rfl⟩
          have hsplit : ∀ (f : StationaryPolicy M) (v : ℕ → ℝ≥0∞),
              ev f Set.univ v = ev f Bᶜ v + E f v := by
            intro f v; funext l
            simp only [hev, hE, Pi.add_apply, Set.mem_univ, if_true, Set.mem_compl_iff]
            by_cases hl : l ∈ B <;> simp [hl]
          have hmassE : ∀ (f : StationaryPolicy M) (v : ℕ → ℝ≥0∞),
              ∑' k, v k = ∑' l, ev f Bᶜ v l + ∑' l, E f v l := by
            intro f v
            rw [← hmass f v, hsplit, ← ENNReal.tsum_add]; rfl
          have hKl_le : ∀ (f : StationaryPolicy M) (v : ℕ → ℝ≥0∞),
              ∑' l, ev f Bᶜ v l ≤ ∑' k, v k := by
            intro f v; rw [hmassE f v]; exact le_self_add
          have hrep : ∀ (f : StationaryPolicy M) (t : ℕ) (u : ℕ → ℝ≥0∞) (j : ℕ),
              (ev f Set.univ)^[t] u j = ∑' k, u k * (ev f Set.univ)^[t] (δ k) j := by
            intro f t
            induction t with
            | zero =>
              intro u j
              simp only [Function.iterate_zero, id, hδ, mul_ite, mul_one, mul_zero]
              rw [tsum_eq_single j (fun k hk => by simp [Ne.symm hk])]; simp
            | succ t ih =>
              intro u j
              simp only [Function.iterate_succ_apply']
              simp only [hev, Set.mem_univ, if_true]
              simp_rw [ih u]
              rw [show (∑' m, (∑' k, u k * (ev f Set.univ)^[t] (δ k) m) * M.P (m, f.1 m) {j}) =
                  ∑' m, ∑' k, u k * ((ev f Set.univ)^[t] (δ k) m * M.P (m, f.1 m) {j}) from by
                    congr 1; funext m; rw [← ENNReal.tsum_mul_right]; congr 1; funext k; ring]
              rw [ENNReal.tsum_comm]; congr 1; funext k; rw [ENNReal.tsum_mul_left]
          have hpos2 : (0 : ℝ≥0∞) < 2⁻¹ := ENNReal.inv_pos.2 ENNReal.ofNat_ne_top
          have hhalf : (2 : ℝ≥0∞)⁻¹ + 2⁻¹ = 1 := ENNReal.inv_two_add_inv_two
          have h2ne : (2 : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 two_ne_zero
          choose Fs hFs using hT
          obtain ⟨t0, ht0⟩ : ∃ t0 : ℕ, t0 = ⌈2 * K⌉₊ := ⟨_, rfl⟩
          obtain ⟨G, hG⟩ : ∃ G : Finset ℕ, G = hBfin.toFinset ∪
              (hBfin.toFinset ×ˢ Finset.range t0).biUnion (fun p => Fs p.1 p.2 2⁻¹ hpos2) := ⟨_, rfl⟩
          have hsplitG : ∀ x : ℕ → ℝ≥0∞, ∑' j, x j = ∑ j ∈ G, x j + ∑' j, (if j ∈ G then 0 else x j) := by
            intro x
            have : ∀ j, x j = (if j ∈ G then x j else 0) + (if j ∈ G then 0 else x j) := by
              intro j; split_ifs <;> simp
            rw [tsum_congr this, ENNReal.tsum_add, tsum_eq_sum (s := G) (fun j hj => by simp [hj])]
            congr 1
            exact Finset.sum_congr rfl (fun j hj => by simp [hj])
          have htight : ∀ (f : StationaryPolicy M) (k : ℕ), k ∈ B → ∀ t, t < t0 →
              2⁻¹ ≤ ∑ j ∈ G, (ev f Set.univ)^[t] (δ k) j := by
            intro f k hk t ht
            have h1 := hmassIt f t (δ k)
            rw [hδm, hsplitG] at h1
            have h2 := hFs k t 2⁻¹ hpos2 f
            have hsub : Fs k t 2⁻¹ hpos2 ⊆ G := by
              rw [hG]
              exact (Finset.subset_biUnion_of_mem (fun p : ℕ × ℕ => Fs p.1 p.2 2⁻¹ hpos2)
                (show (k, t) ∈ hBfin.toFinset ×ˢ Finset.range t0 from
                  Finset.mem_product.2 ⟨hBfin.mem_toFinset.2 hk, Finset.mem_range.2 ht⟩)).trans
                Finset.subset_union_right
            have h3 : ∑' j, (if j ∈ G then 0 else (ev f Set.univ)^[t] (δ k) j) ≤ 2⁻¹ := by
              refine le_trans (ENNReal.tsum_le_tsum fun j => ?_) h2
              by_cases hjG : j ∈ G
              · simp [hjG]
              · have : j ∉ Fs k t 2⁻¹ hpos2 := fun h => hjG (hsub h)
                simp [hjG, this]
            have h4 : (2 : ℝ≥0∞)⁻¹ + 2⁻¹ ≤ ∑ j ∈ G, (ev f Set.univ)^[t] (δ k) j + 2⁻¹ := by
              rw [hhalf, ← h1]; exact add_le_add le_rfl h3
            exact ENNReal.le_of_add_le_add_right h2ne h4
          have hclaim : ∀ (f : StationaryPolicy M) (t : ℕ), t ≤ t0 → ∀ v : ℕ → ℝ≥0∞,
              2⁻¹ * ∑' k, v k ≤ ∑ j ∈ G, (ev f Set.univ)^[t] v j + 2⁻¹ * ∑' k, (ev f Bᶜ)^[t] v k := by
            intro f t
            induction t with
            | zero => intro _ v; exact le_add_self
            | succ t ih =>
              intro ht v
              have e1 : (ev f Set.univ)^[t+1] v =
                  (ev f Set.univ)^[t] (ev f Bᶜ v) + (ev f Set.univ)^[t] (E f v) := by
                rw [Function.iterate_succ_apply, hsplit, hadd]
              have e2 : (ev f Bᶜ)^[t+1] v = (ev f Bᶜ)^[t] (ev f Bᶜ v) := Function.iterate_succ_apply _ _ _
              have i1 := ih (by omega) (ev f Bᶜ v)
              have i2 : 2⁻¹ * ∑' k, E f v k ≤ ∑ j ∈ G, (ev f Set.univ)^[t] (E f v) j := by
                simp_rw [hrep f t (E f v)]
                rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
                rw [← ENNReal.tsum_mul_left]
                refine ENNReal.tsum_le_tsum fun k => ?_
                rw [← Finset.mul_sum, mul_comm]
                by_cases hk : k ∈ B
                · gcongr; exact htight f k hk t (by omega)
                · have : E f v k = 0 := by rw [hE]; simp [hk]
                  simp [this]
              have i3 := hmassE f v
              calc 2⁻¹ * ∑' k, v k
                  = 2⁻¹ * ∑' l, ev f Bᶜ v l + 2⁻¹ * ∑' l, E f v l := by rw [i3, mul_add]
                _ ≤ (∑ j ∈ G, (ev f Set.univ)^[t] (ev f Bᶜ v) j +
                      2⁻¹ * ∑' k, (ev f Bᶜ)^[t] (ev f Bᶜ v) k) +
                    ∑ j ∈ G, (ev f Set.univ)^[t] (E f v) j := add_le_add i1 i2
                _ = ∑ j ∈ G, (ev f Set.univ)^[t+1] v j + 2⁻¹ * ∑' k, (ev f Bᶜ)^[t+1] v k := by
                  rw [e1, e2]; simp only [Pi.add_apply, Finset.sum_add_distrib]; ring
          have ht0pos : 1 ≤ t0 := by
            rw [ht0]; exact Nat.one_le_iff_ne_zero.2 (Nat.pos_iff_ne_zero.1 (Nat.ceil_pos.2 (by linarith)))
          have hKle : ENNReal.ofReal K ≤ ((t0 : ℝ≥0∞) + 1) * 2⁻¹ := by
            have hc : 2 * K ≤ (t0 : ℝ) := by rw [ht0]; exact Nat.le_ceil _
            rw [show ((t0 : ℝ≥0∞) + 1) * 2⁻¹ = ENNReal.ofReal (((t0 : ℝ) + 1) * 2⁻¹) by
              rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) zero_le_one,
                ENNReal.ofReal_natCast, ENNReal.ofReal_one, ENNReal.ofReal_inv_of_pos two_pos,
                ENNReal.ofReal_ofNat]]
            exact ENNReal.ofReal_le_ofReal (by linarith)
          have hm : ∀ (f : StationaryPolicy M) (i : ℕ), ∑' l, (ev f Bᶜ)^[t0] (δ i) l ≤ 2⁻¹ := by
            intro f i
            have hanti : Antitone (fun t => ∑' l, (ev f Bᶜ)^[t] (δ i) l) := by
              refine antitone_nat_of_succ_le fun t => ?_
              show ∑' l, (ev f Bᶜ)^[t+1] (δ i) l ≤ ∑' l, (ev f Bᶜ)^[t] (δ i) l
              rw [Function.iterate_succ_apply']
              exact hKl_le f _
            have hsum : ∑ t ∈ Finset.range (t0 + 1), ∑' l, (ev f Bᶜ)^[t] (δ i) l ≤ meanHit M f B i := by
              rw [hR2]; exact ENNReal.sum_le_tsum _
            have hlow : ((t0 : ℝ≥0∞) + 1) * ∑' l, (ev f Bᶜ)^[t0] (δ i) l ≤
                ∑ t ∈ Finset.range (t0 + 1), ∑' l, (ev f Bᶜ)^[t] (δ i) l := by
              have := Finset.card_nsmul_le_sum (Finset.range (t0 + 1))
                (fun t => ∑' l, (ev f Bᶜ)^[t] (δ i) l) (∑' l, (ev f Bᶜ)^[t0] (δ i) l)
                (fun t ht => hanti (Nat.lt_succ_iff.1 (Finset.mem_range.1 ht)))
              rw [Finset.card_range, nsmul_eq_mul] at this
              push_cast at this
              exact this
            have hlt := lt_of_le_of_lt (hlow.trans hsum) (hKB f i)
            by_contra hc
            push Not at hc
            have : ((t0 : ℝ≥0∞) + 1) * 2⁻¹ ≤ ((t0 : ℝ≥0∞) + 1) * ∑' l, (ev f Bᶜ)^[t0] (δ i) l :=
              by gcongr
            exact absurd (hKle.trans this) (not_le.2 hlt)
          refine ⟨⟨G, t0, ht0pos, ((2 : ℝ≥0∞)⁻¹ * 2⁻¹).toReal,
            ENNReal.toReal_pos (mul_ne_zero (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top)
              (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top)) (ENNReal.mul_ne_top h2ne h2ne), ?_⟩, hinv⟩
          intro f i
          have hfin : ∀ j, (ev f Set.univ)^[t0] (δ i) j ≠ ⊤ := by
            intro j
            refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
            rw [← hδm i, ← hmassIt f t0 (δ i)]
            exact ENNReal.le_tsum j
          simp_rw [hR0]
          rw [← ENNReal.toReal_sum (fun j _ => hfin j)]
          have hS : ∑ j ∈ G, (ev f Set.univ)^[t0] (δ i) j ≠ ⊤ :=
            ENNReal.sum_ne_top.2 (fun j _ => hfin j)
          refine ENNReal.toReal_mono hS ?_
          have h1 := hclaim f t0 le_rfl (δ i)
          rw [hδm, mul_one] at h1
          have h2 : (2 : ℝ≥0∞)⁻¹ * 2⁻¹ + 2⁻¹ * 2⁻¹ ≤ ∑ j ∈ G, (ev f Set.univ)^[t0] (δ i) j + 2⁻¹ * 2⁻¹ := by
            rw [← mul_add, hhalf, mul_one]
            exact h1.trans (add_le_add le_rfl (by gcongr; exact hm f i))
          exact ENNReal.le_of_add_le_add_right (ENNReal.mul_ne_top h2ne h2ne) h2
        have h52_51 : Assumption52 M → Assumption51 M := by
          clear hR1 hR0 hR3 hC hK h53_51 h54_51 h55_51 h51_53
          rintro ⟨K, hKpos, hJ⟩
          choose J hJ using hJ
          have hPsum : ∀ (k : ℕ) (a : A), ∑' l, M.P (k, a) {l} = 1 := by
            intro k a
            have := Measure.tsum_indicator_apply_singleton (M.P (k, a)) Set.univ MeasurableSet.univ
            simpa [Set.indicator_univ] using this
          have hmass : ∀ f v, ∑' l, ev f Set.univ v l = ∑' k, v k := by
            intro f v
            simp only [hev, Set.mem_univ, if_true]
            rw [ENNReal.tsum_comm]
            congr 1; funext k
            rw [ENNReal.tsum_mul_left, hPsum, mul_one]
          have hsplit : ∀ f v (j : ℕ), ∑' l, ev f Set.univ v l =
              ev f Set.univ v j + ∑' l, ev f {j}ᶜ v l := by
            intro f v j
            rw [ENNReal.tsum_eq_add_tsum_ite j]
            congr 1
            congr 1; funext l
            simp only [hev, Set.mem_univ, if_true, Set.mem_compl_iff, Set.mem_singleton_iff]
            by_cases hlj : l = j <;> simp [hlj]
          have hmonoD : ∀ f D v l, ev f D v l ≤ ev f Set.univ v l := by
            intro f D v l; rw [hev, hev, if_pos (Set.mem_univ l)]
            by_cases hlD : l ∈ D
            · rw [if_pos hlD]
            · rw [if_neg hlD]; exact bot_le
          have hmonov : ∀ f (v w : ℕ → ℝ≥0∞), v ≤ w → ev f Set.univ v ≤ ev f Set.univ w := by
            intro f v w hvw l
            simp only [hev, Set.mem_univ, if_true]
            exact ENNReal.tsum_le_tsum fun k => by gcongr; exact hvw k
          have hδsum : ∀ i, ∑' l, δ i l = 1 := by
            intro i; simp only [hδ]; simp
          -- monotonicity of the mean hitting time in the target set
          have hmono : ∀ f (B B' : Set ℕ), B ⊆ B' → ∀ i, meanHit M f B' i ≤ meanHit M f B i := by
            intro f B B' hBB' i
            unfold meanHit
            refine lintegral_mono fun ω => ?_
            have : hitTime B' ω ≤ hitTime B ω := by
              unfold hitTime
              exact le_iInf fun t => iInf_le_of_le ⟨t.1, t.2.1, hBB' t.2.2⟩ le_rfl
            exact ENat.toENNReal_le.mpr this
          -- (1) every invariant set contains `J f`
          have hinv : ∀ f (C : Set ℕ), IsInvariantSet M f C → J f ∈ C := by
            intro f C hCinv
            obtain ⟨⟨i, hi⟩, hC⟩ := hCinv
            by_contra hjC
            have hCm : MeasurableSet C := (Set.to_countable C).measurableSet
            have hstep : ∀ v : ℕ → ℝ≥0∞,
                ∑' l, C.indicator v l ≤ ∑' l, C.indicator (ev f {J f}ᶜ v) l := by
              intro v
              have h1 : ∀ k, C.indicator v k =
                  C.indicator v k * ∑' l, C.indicator (fun l => M.P (k, f.1 k) {l}) l := by
                intro k
                by_cases hk : k ∈ C
                · rw [Measure.tsum_indicator_apply_singleton _ _ hCm, hC k hk, mul_one]
                · simp [hk]
              calc ∑' l, C.indicator v l
                  = ∑' k, ∑' l, C.indicator v k * C.indicator (fun l => M.P (k, f.1 k) {l}) l := by
                    congr 1; funext k; rw [ENNReal.tsum_mul_left]; exact h1 k
                _ = ∑' l, ∑' k, C.indicator v k * C.indicator (fun l => M.P (k, f.1 k) {l}) l :=
                    ENNReal.tsum_comm
                _ ≤ ∑' l, C.indicator (ev f {J f}ᶜ v) l := by
                    refine ENNReal.tsum_le_tsum fun l => ?_
                    by_cases hl : l ∈ C
                    · have hlj : l ∈ ({J f}ᶜ : Set ℕ) := by
                        intro h
                        rw [Set.mem_singleton_iff] at h
                        exact hjC (h ▸ hl)
                      rw [Set.indicator_of_mem hl, hev, if_pos hlj]
                      refine ENNReal.tsum_le_tsum fun k => ?_
                      rw [Set.indicator_of_mem hl]
                      gcongr; exact Set.indicator_le_self _ _ _
                    · simp [hl]
            have hge : ∀ t, 1 ≤ ∑' l, C.indicator ((ev f {J f}ᶜ)^[t] (δ i)) l := by
              intro t
              induction t with
              | zero =>
                simp only [Function.iterate_zero, id]
                calc (1:ℝ≥0∞) = C.indicator (δ i) i := by rw [Set.indicator_of_mem hi, hδ, if_pos rfl]
                  _ ≤ _ := ENNReal.le_tsum i
              | succ t ih =>
                rw [Function.iterate_succ_apply']
                exact ih.trans (hstep _)
            have htop : meanHit M f {J f} i = ⊤ := by
              rw [hR2]
              refine top_unique ?_
              calc (⊤ : ℝ≥0∞) = ∑' _ : ℕ, (1 : ℝ≥0∞) := (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
                _ ≤ _ := ENNReal.tsum_le_tsum fun t =>
                    (hge t).trans (ENNReal.tsum_le_tsum fun l => Set.indicator_le_self _ _ l)
            have := hJ f i
            rw [htop] at this
            exact absurd this (not_lt.mpr le_top)
          -- (2) a common finite target set
          obtain ⟨t₀, ht₀⟩ : ∃ t₀ : ℕ, 2 * K ≤ t₀ := ⟨⌈2 * K⌉₊, Nat.le_ceil _⟩
          have ht1 : ((t₀ : ℝ≥0∞) + 1) ≠ 0 := by simp
          have ht1' : ((t₀ : ℝ≥0∞) + 1) ≠ ⊤ := by simp
          set ε : ℝ≥0∞ := 2⁻¹ * ((t₀ : ℝ≥0∞) + 1)⁻¹ with hεdef
          have hε : 0 < ε := ENNReal.mul_pos (by simp) (ENNReal.inv_ne_zero.mpr ht1')
          have hεt : (t₀ : ℝ≥0∞) * ε ≤ 2⁻¹ := by
            calc (t₀ : ℝ≥0∞) * ε ≤ ((t₀ : ℝ≥0∞) + 1) * ε := by gcongr; exact le_self_add
              _ = 2⁻¹ * (((t₀ : ℝ≥0∞) + 1) * ((t₀ : ℝ≥0∞) + 1)⁻¹) := by rw [hεdef]; ring
              _ = 2⁻¹ := by rw [ENNReal.mul_inv_cancel ht1 ht1', mul_one]
          choose F hF using fun s : ℕ => hT 0 s ε hε
          set G : Finset ℕ := (Finset.range (t₀ + 1)).biUnion F with hGdef
          have hjG : ∀ f, J f ∈ G := by
            intro f
            by_contra hjG
            set j := J f with hjdef
            set w : ℕ → ℕ → ℝ≥0∞ := fun t => (ev f {j}ᶜ)^[t] (δ 0) with hw
            set u : ℕ → ℕ → ℝ≥0∞ := fun t => (ev f Set.univ)^[t] (δ 0) with hu
            have hwu : ∀ t, w t ≤ u t := by
              intro t
              induction t with
              | zero => exact le_rfl
              | succ t ih =>
                intro l
                simp only [hw, hu, Function.iterate_succ_apply']
                exact (hmonoD f _ _ l).trans (hmonov f _ _ ih l)
            have hrec : ∀ t, ∑' l, w t l = ∑' l, w (t+1) l + ev f Set.univ (w t) j := by
              intro t
              rw [← hmass f (w t), hsplit f (w t) j, add_comm]
              simp only [hw, Function.iterate_succ_apply']
            have hdec : ∀ t, ∑' l, w (t+1) l ≤ ∑' l, w t l := fun t => by
              rw [hrec t]; exact le_self_add
            have hkey : ∀ t, 1 ≤ ∑' l, w t l + ∑ s ∈ Finset.range t, u (s+1) j := by
              intro t
              induction t with
              | zero => simp [hw, hδsum]
              | succ t ih =>
                refine ih.trans ?_
                have hut : ev f Set.univ (w t) j ≤ u (t+1) j := by
                  have : u (t+1) = ev f Set.univ (u t) := by
                    simp only [hu, Function.iterate_succ_apply']
                  rw [this]
                  exact hmonov f _ _ (hwu t) j
                calc ∑' l, w t l + ∑ s ∈ Finset.range t, u (s+1) j
                    = ∑' l, w (t+1) l + (ev f Set.univ (w t) j + ∑ s ∈ Finset.range t, u (s+1) j) := by
                      rw [hrec t, add_assoc]
                  _ ≤ ∑' l, w (t+1) l + (u (t+1) j + ∑ s ∈ Finset.range t, u (s+1) j) := by gcongr
                  _ = ∑' l, w (t+1) l + ∑ s ∈ Finset.range (t+1), u (s+1) j := by
                      rw [Finset.sum_range_succ, add_comm (u (t+1) j)]
            have hant : Antitone (fun t => ∑' l, w t l) := antitone_nat_of_succ_le hdec
            have hsum : ((t₀ : ℝ≥0∞) + 1) * ∑' l, w t₀ l < ENNReal.ofReal K := by
              have h1 : ((t₀ : ℝ≥0∞) + 1) * ∑' l, w t₀ l ≤ ∑ t ∈ Finset.range (t₀ + 1), ∑' l, w t l := by
                have : ∀ t ∈ Finset.range (t₀ + 1), ∑' l, w t₀ l ≤ ∑' l, w t l := by
                  intro t ht
                  exact hant (by simp at ht; omega)
                calc ((t₀ : ℝ≥0∞) + 1) * ∑' l, w t₀ l = ∑ t ∈ Finset.range (t₀ + 1), ∑' l, w t₀ l := by
                      simp [Finset.sum_const, nsmul_eq_mul]
                  _ ≤ _ := Finset.sum_le_sum this
              have h2 : ∑ t ∈ Finset.range (t₀ + 1), ∑' l, w t l ≤ meanHit M f {j} 0 := by
                rw [hR2]; exact ENNReal.sum_le_tsum _
              exact (h1.trans h2).trans_lt (hJ f 0)
            have hK2 : 2 * ENNReal.ofReal K ≤ (t₀ : ℝ≥0∞) + 1 := by
              have : ENNReal.ofReal (2 * K) ≤ (t₀ : ℝ≥0∞) := by
                rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal ht₀
              rw [ENNReal.ofReal_mul (by norm_num)] at this
              simpa using this.trans le_self_add
            have hm2 : 2 * ∑' l, w t₀ l < 1 := by
              have h3 : ((t₀ : ℝ≥0∞) + 1) * (2 * ∑' l, w t₀ l) < ((t₀ : ℝ≥0∞) + 1) * 1 := by
                calc ((t₀ : ℝ≥0∞) + 1) * (2 * ∑' l, w t₀ l)
                    = 2 * (((t₀ : ℝ≥0∞) + 1) * ∑' l, w t₀ l) := by ring
                  _ < 2 * ENNReal.ofReal K := (ENNReal.mul_lt_mul_iff_right (by norm_num : (2:ℝ≥0∞) ≠ 0) (by norm_num : (2:ℝ≥0∞) ≠ ⊤)).mpr hsum
                  _ ≤ ((t₀ : ℝ≥0∞) + 1) * 1 := by rw [mul_one]; exact hK2
              exact (ENNReal.mul_lt_mul_iff_right ht1 ht1').mp h3
            have hsmall : ∑ s ∈ Finset.range t₀, u (s+1) j ≤ 2⁻¹ := by
              refine le_trans ?_ hεt
              calc ∑ s ∈ Finset.range t₀, u (s+1) j ≤ ∑ s ∈ Finset.range t₀, ε := by
                    refine Finset.sum_le_sum fun s hs => ?_
                    have hjF : j ∉ F (s+1) := by
                      intro hj
                      apply hjG
                      rw [hGdef, Finset.mem_biUnion]
                      exact ⟨s+1, by simp at hs ⊢; omega, hj⟩
                    refine le_trans ?_ (hF (s+1) f)
                    refine le_trans ?_ (ENNReal.le_tsum j)
                    simp [hu, hjF]
                _ = (t₀ : ℝ≥0∞) * ε := by simp [Finset.sum_const, nsmul_eq_mul]
            have hfin : 1 ≤ ∑' l, w t₀ l + 2⁻¹ := (hkey t₀).trans (by gcongr)
            have h4 : (2 : ℝ≥0∞) ≤ 2 * ∑' l, w t₀ l + 1 := by
              calc (2 : ℝ≥0∞) = 2 * 1 := by ring
                _ ≤ 2 * (∑' l, w t₀ l + 2⁻¹) := mul_le_mul_of_nonneg_left hfin bot_le
                _ = 2 * ∑' l, w t₀ l + 1 := by
                    rw [mul_add, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
            have h5 : 2 * ∑' l, w t₀ l + 1 < 2 := by
              calc 2 * ∑' l, w t₀ l + 1 < 1 + 1 := ENNReal.add_lt_add_right (by norm_num) hm2
                _ = 2 := by norm_num
            exact absurd (h4.trans_lt h5) (lt_irrefl _)
          refine ⟨⟨↑G, G.finite_toSet, K, hKpos, fun f i => ?_⟩, ?_⟩
          · exact (hmono f {J f} ↑G (by simpa using hjG f) i).trans_lt (hJ f i)
          · intro f C D hC hD hdisj
            exact Set.disjoint_left.mp hdisj (hinv f C hC) (hinv f D hD)
        have h51_52 : Assumption51 M → Assumption52 M := by
          intro h51
          clear h52_51 h54_51 h55_51 h53_51 hR3 hR1
          obtain ⟨⟨B, n, hn1, α, hα0, hαB⟩, hNT⟩ := h51_53 h51
          clear h51_53 h51
          -- basic facts about ev
          have hPsum : ∀ (k : ℕ) (a : A), ∑' l, M.P (k, a) {l} = 1 := by
            intro k a
            have := (M.P (k, a)).tsum_indicator_apply_singleton Set.univ MeasurableSet.univ
            simpa using this
          have hδsum : ∀ i, ∑' l, δ i l = 1 := by
            intro i; simp_rw [hδ]; exact tsum_ite_eq i 1
          have hev_univ : ∀ (f : StationaryPolicy M) v l, ev f Set.univ v l = ∑' k, v k * M.P (k, f.1 k) {l} := by
            intro f v l; rw [hev]; simp
          have hmass1 : ∀ (f : StationaryPolicy M) v, ∑' l, ev f Set.univ v l = ∑' k, v k := by
            intro f v
            simp_rw [hev_univ]
            rw [ENNReal.tsum_comm]
            congr 1; funext k
            rw [ENNReal.tsum_mul_left, hPsum, mul_one]
          have hevD : ∀ (f : StationaryPolicy M) D v l, ev f D v l ≤ ev f Set.univ v l := by
            intro f D v l; rw [hev f D, hev_univ]; split_ifs <;> simp
          have hmassD : ∀ (f : StationaryPolicy M) D v, ∑' l, ev f D v l ≤ ∑' k, v k := by
            intro f D v; rw [← hmass1 f v]; exact ENNReal.tsum_le_tsum (fun l => hevD f D v l)
          have hmonov : ∀ (f : StationaryPolicy M) D v w, v ≤ w → ev f D v ≤ ev f D w := by
            intro f D v w hvw l; rw [hev, hev]; split_ifs
            · exact ENNReal.tsum_le_tsum fun k => by gcongr; exact hvw k
            · exact le_rfl
          have hiterD : ∀ (f : StationaryPolicy M) D t v, (ev f D)^[t] v ≤ (ev f Set.univ)^[t] v := by
            intro f D t
            induction t with
            | zero => intro v; exact le_rfl
            | succ t ih =>
              intro v
              rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
              exact fun l => (hevD f D _ l).trans (hmonov f Set.univ _ _ (ih v) l)
          have hlin : ∀ (f : StationaryPolicy M) D t w l,
              (ev f D)^[t] w l = ∑' k, w k * (ev f D)^[t] (δ k) l := by
            intro f D t
            induction t with
            | zero =>
              intro w l
              simp only [Function.iterate_zero, id_eq, hδ]
              rw [tsum_eq_single l (fun k hk => by simp [Ne.symm hk])]; simp
            | succ t ih =>
              intro w l
              simp only [Function.iterate_succ_apply']
              rw [hev]
              simp_rw [hev f D _ l]
              split_ifs with hl
              · simp_rw [ih w]
                simp_rw [← ENNReal.tsum_mul_right]
                rw [ENNReal.tsum_comm]
                congr 1; funext k
                rw [← ENNReal.tsum_mul_left]; congr 1; funext m; ring
              · simp
          have hmass1' : ∀ (f : StationaryPolicy M) t i, ∑' l, (ev f Set.univ)^[t] (δ i) l = 1 := by
            intro f t i
            induction t with
            | zero => exact hδsum i
            | succ t ih => rw [Function.iterate_succ_apply', hmass1, ih]
          obtain ⟨m, hm⟩ : ∃ m : StationaryPolicy M → Set ℕ → ℕ → ℕ → ℝ≥0∞,
              ∀ f D t i, m f D t i = ∑' l, (ev f D)^[t] (δ i) l :=
            ⟨fun f D t i => ∑' l, (ev f D)^[t] (δ i) l, fun _ _ _ _ => rfl⟩
          have hmcomp : ∀ (f : StationaryPolicy M) D s t i,
              m f D (s + t) i = ∑' k, (ev f D)^[s] (δ i) k * m f D t k := by
            intro f D s t i
            rw [hm, Nat.add_comm, Function.iterate_add_apply]
            simp_rw [hlin f D t ((ev f D)^[s] (δ i)), hm]
            rw [ENNReal.tsum_comm]
            congr 1; funext k; rw [ENNReal.tsum_mul_left]
          have hmanti : ∀ (f : StationaryPolicy M) D i, Antitone (fun t => m f D t i) := by
            intro f D i
            refine antitone_nat_of_succ_le fun t => ?_
            simp only [hm]
            rw [Function.iterate_succ_apply']
            exact hmassD f D _
          have hmle1 : ∀ (f : StationaryPolicy M) D t i, m f D t i ≤ 1 := by
            intro f D t i
            have h0 : m f D 0 i = 1 := by rw [hm]; exact hδsum i
            rw [← h0]; exact hmanti f D i (Nat.zero_le t)
          have hstrict : ∀ (f : StationaryPolicy M) (j b t : ℕ), 1 ≤ t →
              0 < (ev f Set.univ)^[t] (δ b) j → m f {j}ᶜ t b < 1 := by
            intro f j b t ht hpos
            obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
            have hw0 : (ev f {j}ᶜ)^[s+1] (δ b) j = 0 := by
              rw [Function.iterate_succ_apply', hev]; simp
            have hle : ∀ l, (ev f {j}ᶜ)^[s+1] (δ b) l +
                (if l = j then (ev f Set.univ)^[s+1] (δ b) j else 0) ≤ (ev f Set.univ)^[s+1] (δ b) l := by
              intro l
              split_ifs with hl
              · subst hl; rw [hw0, zero_add]
              · rw [add_zero]; exact hiterD f {j}ᶜ (s+1) (δ b) l
            have hsum := ENNReal.tsum_le_tsum hle
            rw [ENNReal.tsum_add, tsum_ite_eq, hmass1'] at hsum
            rw [hm]
            have hne : ∑' l, (ev f {j}ᶜ)^[s+1] (δ b) l ≠ ⊤ :=
              ne_top_of_le_ne_top ENNReal.one_ne_top (le_trans le_self_add hsum)
            exact lt_of_lt_of_le (ENNReal.lt_add_right hne hpos.ne') hsum
          -- reachability
          have htrans : ∀ (f : StationaryPolicy M) (a x y s t : ℕ), 0 < (ev f Set.univ)^[s] (δ a) x →
              0 < (ev f Set.univ)^[t] (δ x) y → 0 < (ev f Set.univ)^[s + t] (δ a) y := by
            intro f a x y s t h1 h2
            rw [Nat.add_comm, Function.iterate_add_apply, hlin f Set.univ t]
            exact lt_of_lt_of_le (ENNReal.mul_pos h1.ne' h2.ne') (ENNReal.le_tsum (f := fun k => (ev f Set.univ)^[s] (δ a) k * (ev f Set.univ)^[t] (δ k) y) x)
          have hrefl : ∀ (f : StationaryPolicy M) (b : ℕ), 0 < (ev f Set.univ)^[0] (δ b) b := by
            intro f b; simp [hδ]
          have hinv : ∀ (f : StationaryPolicy M) (b : ℕ),
              IsInvariantSet M f {x | ∃ t, 0 < (ev f Set.univ)^[t] (δ b) x} := by
            intro f b
            refine ⟨⟨b, 0, hrefl f b⟩, ?_⟩
            rintro x ⟨t, ht⟩
            have hy : ∀ y, y ∉ {x | ∃ t, 0 < (ev f Set.univ)^[t] (δ b) x} → M.P (x, f.1 x) {y} = 0 := by
              intro y hy
              by_contra hne
              apply hy
              refine ⟨t + 1, ?_⟩
              rw [Function.iterate_succ_apply', hev_univ]
              exact lt_of_lt_of_le (ENNReal.mul_pos ht.ne' hne)
                (ENNReal.le_tsum (f := fun k => (ev f Set.univ)^[t] (δ b) k * M.P (k, f.1 k) {y}) x)
            rw [← prob_compl_eq_zero_iff MeasurableSet.of_discrete]
            rw [← Set.biUnion_of_singleton {x | ∃ t, 0 < (ev f Set.univ)^[t] (δ b) x}ᶜ]
            exact (measure_biUnion_null_iff (Set.to_countable _)).2 hy
          -- Doeblin in ENNReal
          have hDoe : ∀ (f : StationaryPolicy M) i, ENNReal.ofReal α ≤ ∑ j ∈ B, (ev f Set.univ)^[n] (δ i) j := by
            intro f i
            have hfin : ∀ j, (ev f Set.univ)^[n] (δ i) j ≠ ⊤ := fun j =>
              ne_top_of_le_ne_top ENNReal.one_ne_top
                ((ENNReal.le_tsum (f := fun l => (ev f Set.univ)^[n] (δ i) l) j).trans (hmass1' f n i).le)
            have h := hαB f i
            simp_rw [hR0] at h
            rw [← ENNReal.toReal_sum (fun j _ => hfin j)] at h
            calc ENNReal.ofReal α ≤ ENNReal.ofReal (∑ j ∈ B, (ev f Set.univ)^[n] (δ i) j).toReal :=
                  ENNReal.ofReal_le_ofReal h
              _ = _ := ENNReal.ofReal_toReal (by
                  rw [ne_eq, ENNReal.sum_eq_top]; push_neg; exact fun j _ => hfin j)
          have hDoe' : ∀ (f : StationaryPolicy M) x, ∃ j ∈ B, 0 < (ev f Set.univ)^[n] (δ x) j := by
            intro f x
            by_contra hc
            push_neg at hc
            have h := hDoe f x
            rw [Finset.sum_eq_zero (fun j hj => le_antisymm (hc j hj) bot_le)] at h
            exact (ENNReal.ofReal_pos.2 hα0).ne' (le_antisymm h bot_le)
          have hBne : B.Nonempty := by
            by_contra hB
            rw [Finset.not_nonempty_iff_eq_empty] at hB
            obtain ⟨j, hj, -⟩ := hDoe' ⟨fun i => (M.U_nonempty i).some, fun i => (M.U_nonempty i).some_mem⟩ 0
            simp [hB] at hj
          -- combinatorial step: a state of B reachable (at a positive time) from all of B
          have hcomb : ∀ f : StationaryPolicy M, ∃ b0 ∈ B, ∀ b ∈ B, ∃ t, 1 ≤ t ∧
              0 < (ev f Set.univ)^[t] (δ b) b0 := by
            intro f
            obtain ⟨b0, hb0, hmin⟩ := Finset.exists_min_image B
              (fun b => (B.filter (fun x => ∃ t, 0 < (ev f Set.univ)^[t] (δ b) x)).card) hBne
            refine ⟨b0, hb0, fun b hb => ?_⟩
            have hnd := hNT f _ _ (hinv f b) (hinv f b0)
            rw [Set.not_disjoint_iff] at hnd
            obtain ⟨x, ⟨t1, ht1⟩, ⟨t2, ht2⟩⟩ := hnd
            obtain ⟨j', hj'B, hj'⟩ := hDoe' f x
            have hsub : B.filter (fun y => ∃ t, 0 < (ev f Set.univ)^[t] (δ j') y) ⊆
                B.filter (fun y => ∃ t, 0 < (ev f Set.univ)^[t] (δ b0) y) := by
              intro y hy
              rw [Finset.mem_filter] at hy ⊢
              obtain ⟨hyB, t, ht⟩ := hy
              exact ⟨hyB, _, htrans f b0 j' y _ t (htrans f b0 x j' t2 n ht2 hj') ht⟩
            have heq := Finset.eq_of_subset_of_card_le hsub (hmin j' hj'B)
            have hb0mem : b0 ∈ B.filter (fun y => ∃ t, 0 < (ev f Set.univ)^[t] (δ j') y) := by
              rw [heq, Finset.mem_filter]; exact ⟨hb0, 0, hrefl f b0⟩
            rw [Finset.mem_filter] at hb0mem
            obtain ⟨-, t3, ht3⟩ := hb0mem
            exact ⟨t1 + n + t3, by omega, htrans f b j' b0 _ t3 (htrans f b x j' t1 n ht1 hj') ht3⟩
          have hsingle : ∀ f : StationaryPolicy M, ∃ b0 ∈ B, ∃ T, ∀ b ∈ B, m f {b0}ᶜ T b < 1 := by
            intro f
            obtain ⟨b0, hb0, h⟩ := hcomb f
            choose! t ht1 ht2 using h
            refine ⟨b0, hb0, ∑ b ∈ B, t b, fun b hb => ?_⟩
            exact lt_of_le_of_lt (hmanti f _ b (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hb))
              (hstrict f b0 b (t b) (ht1 b hb) (ht2 b hb))
          -- upper semicontinuity of the killed mass in the policy
          have husc : ∀ (fs : ℕ → StationaryPolicy M) (f : StationaryPolicy M), PolicyTendsto M fs f →
              ∀ (D : Set ℕ) (t b : ℕ) (ε : ℝ≥0∞), 0 < ε →
                ∀ᶠ k in atTop, m (fs k) D t b < m f D t b + ε := by
            intro fs f hf D t b ε hε
            by_cases hεt : ε = ⊤
            · refine Filter.Eventually.of_forall fun k => ?_
              rw [hεt, add_top]; exact lt_of_le_of_lt (hmle1 _ D t b) ENNReal.one_lt_top
            obtain ⟨F, hF⟩ := hT b t (ε / 2) (ENNReal.half_pos hε.ne')
            have hsplit : ∀ g : StationaryPolicy M, m g D t b ≤ ∑ l ∈ F, (ev g D)^[t] (δ b) l + ε / 2 := by
              intro g
              rw [hm]
              have hpt : ∀ l, (ev g D)^[t] (δ b) l = (if l ∈ F then (ev g D)^[t] (δ b) l else 0) +
                  (if l ∈ F then 0 else (ev g D)^[t] (δ b) l) := by
                intro l; split_ifs <;> simp
              rw [tsum_congr hpt, ENNReal.tsum_add]
              gcongr
              · rw [tsum_eq_sum (s := F) (fun l hl => by simp [hl])]
                exact (Finset.sum_congr rfl fun l hl => by simp [hl]).le
              · refine le_trans (ENNReal.tsum_le_tsum fun l => ?_) (hF g)
                split_ifs
                · exact le_rfl
                · exact hiterD g D t (δ b) l
            have hlim := tendsto_finsetSum F (fun l _ => hC fs f hf D t b l)
            have hlt : ∑ l ∈ F, (ev f D)^[t] (δ b) l < m f D t b + ε / 2 := by
              refine lt_of_le_of_lt ?_ (ENNReal.lt_add_right (ne_top_of_le_ne_top ENNReal.one_ne_top (hmle1 f D t b))
                (ENNReal.half_pos hε.ne').ne')
              rw [hm]; exact ENNReal.sum_le_tsum F
            filter_upwards [hlim.eventually_lt_const hlt] with k hk
            calc m (fs k) D t b ≤ ∑ l ∈ F, (ev (fs k) D)^[t] (δ b) l + ε / 2 := hsplit _
              _ < m f D t b + ε / 2 + ε / 2 := ENNReal.add_lt_add_right (ENNReal.div_ne_top hεt (by norm_num)) hk
              _ = m f D t b + ε := by rw [add_assoc, ENNReal.add_halves]
          -- uniform version
          have hunif : ∃ T : ℕ, ∃ γ : ℝ≥0∞, 0 < γ ∧ γ ≤ 1 ∧ ∀ f : StationaryPolicy M, ∃ j ∈ B,
              ∀ b ∈ B, m f {j}ᶜ T b ≤ 1 - γ := by
            by_contra hcon
            push_neg at hcon
            have hγpos : ∀ k : ℕ, (0 : ℝ≥0∞) < ((k : ℝ≥0∞) + 1)⁻¹ := fun k =>
              ENNReal.inv_pos.2 (by simp)
            have hγle : ∀ k : ℕ, ((k : ℝ≥0∞) + 1)⁻¹ ≤ 1 := fun k =>
              ENNReal.inv_le_one.2 le_add_self
            choose fs hfs using fun k : ℕ => hcon k _ (hγpos k) (hγle k)
            obtain ⟨f, φ, hφ, hconv⟩ := hK fs
            obtain ⟨b0, hb0, T0, hT0⟩ := hsingle f
            set q := B.sup (fun b => m f {b0}ᶜ T0 b) with hqdef
            have hq : q < 1 := (Finset.sup_lt_iff (by simp)).2 hT0
            set η := 1 - q with hηdef
            have hη : 0 < η := tsub_pos_of_lt hq
            have hqη : q + η = 1 := add_tsub_cancel_of_le hq.le
            have hη2 : 0 < η / 2 := ENNReal.half_pos hη.ne'
            have E1 : ∀ᶠ k in atTop, ∀ b ∈ B, m (fs (φ k)) {b0}ᶜ T0 b < m f {b0}ᶜ T0 b + η / 2 :=
              (Filter.eventually_all_finset B).2 fun b _ => husc (fs ∘ φ) f hconv {b0}ᶜ T0 b _ hη2
            have htend : Tendsto (fun k : ℕ => (((φ k : ℕ) : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
              have h1 : Tendsto (fun k : ℕ => (((k + 1 : ℕ) : ℝ≥0∞))⁻¹) atTop (𝓝 0) :=
                (tendsto_add_atTop_iff_nat 1).2 ENNReal.tendsto_inv_nat_nhds_zero
              simp only [Nat.cast_add, Nat.cast_one] at h1
              exact h1.comp hφ.tendsto_atTop
            have E2 : ∀ᶠ k in atTop, (((φ k : ℕ) : ℝ≥0∞) + 1)⁻¹ < η / 2 :=
              htend.eventually_lt_const hη2
            have E3 : ∀ᶠ k in atTop, T0 ≤ φ k := tendsto_atTop.1 hφ.tendsto_atTop T0
            obtain ⟨k, ⟨hk1, hk2⟩, hk3⟩ := ((E1.and E2).and E3).exists
            obtain ⟨b, hb, hbm⟩ := hfs (φ k) b0 hb0
            have h1 : m (fs (φ k)) {b0}ᶜ (φ k) b < q + η / 2 :=
              lt_of_le_of_lt (hmanti _ _ b hk3) (lt_of_lt_of_le (hk1 b hb)
                (add_le_add_left (Finset.le_sup (f := fun b => m f {b0}ᶜ T0 b) hb) _))
            have h2 : 1 - η / 2 ≤ 1 - (((φ k : ℕ) : ℝ≥0∞) + 1)⁻¹ := tsub_le_tsub_left hk2.le _
            have h3 : 1 - η / 2 < q + η / 2 := lt_of_le_of_lt h2 (lt_trans hbm h1)
            have hη2le : η / 2 ≤ 1 := le_trans (ENNReal.half_le_self) (tsub_le_self)
            rw [ENNReal.sub_lt_iff_lt_right (ne_top_of_le_ne_top ENNReal.one_ne_top hη2le) hη2le,
              add_assoc, ENNReal.add_halves, hqη] at h3
            exact lt_irrefl _ h3
          obtain ⟨T, γ, hγ0, hγ1, hTγ⟩ := hunif
          clear husc hsingle hcomb hinv hK hC hT
          have hc0 : γ * ENNReal.ofReal α ≠ 0 := mul_ne_zero hγ0.ne' (ENNReal.ofReal_pos.2 hα0).ne'
          have hcT : γ * ENNReal.ofReal α ≠ ⊤ :=
            ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top hγ1) ENNReal.ofReal_ne_top
          have hxT : ((n + T : ℕ) : ℝ≥0∞) * (γ * ENNReal.ofReal α)⁻¹ ≠ ⊤ :=
            ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.inv_ne_top.2 hc0)
          refine ⟨(((n + T : ℕ) : ℝ≥0∞) * (γ * ENNReal.ofReal α)⁻¹).toReal + 1, by positivity, fun f => ?_⟩
          obtain ⟨j, hjB, hj⟩ := hTγ f
          refine ⟨j, fun i => ?_⟩
          set c := γ * ENNReal.ofReal α with hcdef
          set L := n + T with hLdef
          -- one block
          have hblock : ∀ i, m f {j}ᶜ L i ≤ 1 - c := by
            intro i
            have h1 : m f {j}ᶜ L i ≤ ∑' k, (ev f Set.univ)^[n] (δ i) k * m f {j}ᶜ T k := by
              rw [hLdef, hmcomp]
              exact ENNReal.tsum_le_tsum fun k => by gcongr; exact hiterD f _ n (δ i) k
            have hBsum : ∑ k ∈ B, (ev f Set.univ)^[n] (δ i) k =
                ∑' k, (if k ∈ B then (ev f Set.univ)^[n] (δ i) k else 0) := by
              rw [tsum_eq_sum (s := B) (fun k hk => by simp [hk])]
              exact Finset.sum_congr rfl fun k hk => by simp [hk]
            have h2 : ∑' k, (ev f Set.univ)^[n] (δ i) k * m f {j}ᶜ T k +
                γ * ∑ k ∈ B, (ev f Set.univ)^[n] (δ i) k ≤ 1 := by
              rw [hBsum, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add, ← hmass1' f n i]
              refine ENNReal.tsum_le_tsum fun k => ?_
              split_ifs with hk
              · calc (ev f Set.univ)^[n] (δ i) k * m f {j}ᶜ T k + γ * (ev f Set.univ)^[n] (δ i) k
                    = (ev f Set.univ)^[n] (δ i) k * (m f {j}ᶜ T k + γ) := by ring
                  _ ≤ (ev f Set.univ)^[n] (δ i) k * (1 - γ + γ) := by gcongr; exact hj k hk
                  _ = (ev f Set.univ)^[n] (δ i) k := by rw [tsub_add_cancel_of_le hγ1, mul_one]
              · rw [mul_zero, add_zero]
                calc _ ≤ (ev f Set.univ)^[n] (δ i) k * 1 := by gcongr; exact hmle1 f _ T k
                  _ = _ := mul_one _
            have h3 : ∑' k, (ev f Set.univ)^[n] (δ i) k * m f {j}ᶜ T k + c ≤ 1 :=
              le_trans (by rw [hcdef]; gcongr; exact hDoe f i) h2
            exact le_trans h1 (ENNReal.le_sub_of_add_le_right hcT h3)
          have hc1 : c ≤ 1 := by
            calc c ≤ γ * ∑ k ∈ B, (ev f Set.univ)^[n] (δ i) k := by rw [hcdef]; gcongr; exact hDoe f i
              _ ≤ 1 * 1 := by
                gcongr
                exact le_trans (ENNReal.sum_le_tsum B) (hmass1' f n i).le
              _ = 1 := one_mul 1
          have hgeo : ∀ a i, m f {j}ᶜ (a * L) i ≤ (1 - c) ^ a := by
            intro a
            induction a with
            | zero => intro i; rw [zero_mul, hm]; simp [hδsum]
            | succ a ih =>
              intro i
              rw [show (a + 1) * L = L + a * L by ring, hmcomp]
              calc ∑' k, (ev f {j}ᶜ)^[L] (δ i) k * m f {j}ᶜ (a * L) k
                  ≤ ∑' k, (ev f {j}ᶜ)^[L] (δ i) k * (1 - c) ^ a :=
                    ENNReal.tsum_le_tsum fun k => by gcongr; exact ih k
                _ = m f {j}ᶜ L i * (1 - c) ^ a := by rw [ENNReal.tsum_mul_right, hm]
                _ ≤ (1 - c) * (1 - c) ^ a := by gcongr; exact hblock i
                _ = (1 - c) ^ (a + 1) := by rw [pow_succ, mul_comm]
          have : NeZero L := ⟨by omega⟩
          have hsum : ∑' t, m f {j}ᶜ t i ≤ (L : ℝ≥0∞) * c⁻¹ := by
            calc ∑' t, m f {j}ᶜ t i = ∑' p : ℕ × Fin L, m f {j}ᶜ ((Nat.divModEquiv L).symm p) i :=
                  ((Nat.divModEquiv L).symm.tsum_eq (fun t => m f {j}ᶜ t i)).symm
              _ = ∑' a, ∑' b : Fin L, m f {j}ᶜ (a * L + b) i :=
                  ENNReal.tsum_prod (f := fun (a : ℕ) (b : Fin L) => m f {j}ᶜ (a * L + b) i)
              _ ≤ ∑' a, ∑' b : Fin L, (1 - c) ^ a := by
                  refine ENNReal.tsum_le_tsum fun a => ENNReal.tsum_le_tsum fun b => ?_
                  exact le_trans (hmanti f _ i (Nat.le_add_right _ _)) (hgeo a i)
              _ = ∑' a, (L : ℝ≥0∞) * (1 - c) ^ a := by
                  congr 1; funext a
                  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              _ = (L : ℝ≥0∞) * c⁻¹ := by
                  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.sub_sub_cancel ENNReal.one_ne_top hc1]
          have hmh : meanHit M f {j} i = ∑' t, m f {j}ᶜ t i := by
            rw [hR2]; simp_rw [hm]
          rw [hmh, ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one, ENNReal.ofReal_toReal hxT,
            ENNReal.ofReal_one]
          exact lt_of_le_of_lt hsum (ENNReal.lt_add_right hxT one_ne_zero)
        have h51_54 : (∀ f : StationaryPolicy M, IsAperiodic M f) → Assumption51 M → Assumption54 M := by
          clear hR1 hT h53_51 h54_51 h55_51 h52_51
          intro hap h51
          obtain ⟨P, hP⟩ : ∃ P : StationaryPolicy M → ℕ → ℕ → ℕ → ℝ≥0∞,
              ∀ g n i k, P g n i k = (ev g Set.univ)^[n] (δ i) k := ⟨_, fun _ _ _ _ => rfl⟩
          have hrow1 : ∀ (k : ℕ) (a : A), ∑' l, M.P (k, a) {l} = 1 := by
            intro k a
            have := Measure.tsum_indicator_apply_singleton (M.P (k, a)) Set.univ MeasurableSet.univ
            simpa using this
          have hevδ : ∀ (g : StationaryPolicy M) (l m : ℕ), ev g Set.univ (δ l) m = M.P (l, g.1 l) {m} := by
            intro g l m
            rw [hev]
            simp [hδ]
          have hLIN : ∀ (g : StationaryPolicy M) (a : ℕ) (v : ℕ → ℝ≥0∞) (k : ℕ),
              (ev g Set.univ)^[a] v k = ∑' l, v l * P g a l k := by
            intro g a
            induction a with
            | zero =>
              intro v k
              simp only [Function.iterate_zero, id, hP, hδ, mul_ite, mul_one, mul_zero]
              rw [tsum_eq_single k (fun l hl => by simp [Ne.symm hl])]; simp
            | succ a ih =>
              intro v k
              rw [Function.iterate_succ_apply, ih]
              have h2 : ∀ l, P g (a + 1) l k = ∑' m, M.P (l, g.1 l) {m} * P g a m k := by
                intro l
                rw [hP, Function.iterate_succ_apply, ih]
                simp_rw [hevδ]
              simp_rw [h2, hev]
              simp only [Set.mem_univ, if_true]
              simp_rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
              rw [ENNReal.tsum_comm]
              congr 1; funext m; congr 1; funext l; ring
          have hCK : ∀ (g : StationaryPolicy M) (a b i k : ℕ),
              P g (a + b) i k = ∑' l, P g b i l * P g a l k := by
            intro g a b i k
            rw [hP, Function.iterate_add_apply, hLIN]
            simp_rw [hP]
          have hMASS : ∀ (g : StationaryPolicy M) (t i : ℕ), ∑' k, P g t i k = 1 := by
            intro g t i
            induction t with
            | zero =>
              simp only [hP, Function.iterate_zero, id, hδ]
              rw [tsum_eq_single i (fun l hl => by simp [hl])]; simp
            | succ t ih =>
              simp_rw [hP, Function.iterate_succ_apply', hev]
              simp only [Set.mem_univ, if_true]
              rw [ENNReal.tsum_comm]
              simp_rw [ENNReal.tsum_mul_left, hrow1, mul_one]
              simpa [hP] using ih
          have hle1 : ∀ (g : StationaryPolicy M) (t i k : ℕ), P g t i k ≤ 1 := by
            intro g t i k
            rw [← hMASS g t i]; exact ENNReal.le_tsum k
          have hnstep : ∀ (g : StationaryPolicy M) (n i j : ℕ), nstep M g n i j = (P g n i j).toReal := by
            intro g n i j; rw [hR0, hP]
          have hNT0 : ∀ (S : ℕ → Prop), (∀ a b, S a → S b → S (a + b)) →
              (∀ d : ℕ, (∀ n, S n → d ∣ n) → d = 1) → (∀ n, S n → 1 ≤ n) →
              ∃ N, ∀ m, N ≤ m → S m := by
            intro S hadd hgcd hpos
            classical
            -- S₀ = S ∪ {0}
            let S0 : ℕ → Prop := fun n => n = 0 ∨ S n
            have h0add : ∀ a b, S0 a → S0 b → S0 (a + b) := by
              rintro a b (rfl | ha) (rfl | hb)
              · left; rfl
              · right; simpa using hb
              · right; simpa using ha
              · right; exact hadd a b ha hb
            have h0mul : ∀ k a, S0 a → S0 (k * a) := by
              intro k a ha
              induction k with
              | zero => left; simp
              | succ k ih => rw [Nat.succ_mul]; exact h0add _ _ ih ha
            let T : ℤ → Prop := fun z => ∃ a b : ℕ, S0 a ∧ S0 b ∧ z = (a : ℤ) - b
            have hTadd : ∀ x y, T x → T y → T (x + y) := by
              rintro x y ⟨a, b, ha, hb, rfl⟩ ⟨c, d, hc, hd, rfl⟩
              exact ⟨a + c, b + d, h0add _ _ ha hc, h0add _ _ hb hd, by push_cast; ring⟩
            have hTneg : ∀ x, T x → T (-x) := by
              rintro x ⟨a, b, ha, hb, rfl⟩
              exact ⟨b, a, hb, ha, by ring⟩
            have hTS : ∀ n, S n → T n := fun n hn => ⟨n, 0, Or.inr hn, Or.inl rfl, by simp⟩
            have hTmul : ∀ (k : ℕ) x, T x → T ((k : ℤ) * x) := by
              intro k x hx
              induction k with
              | zero => exact ⟨0, 0, Or.inl rfl, Or.inl rfl, by simp⟩
              | succ k ih => have := hTadd _ _ ih hx; convert this using 1; push_cast; ring
            -- S nonempty
            have hne : ∃ n, S n := by
              by_contra h
              push_neg at h
              have := hgcd 0 (fun n hn => absurd hn (h n))
              exact absurd this (by norm_num)
            have hex : ∃ d : ℕ, 0 < d ∧ T d := by
              obtain ⟨n, hn⟩ := hne
              exact ⟨n, hpos n hn, hTS n hn⟩
            let d := Nat.find hex
            have hd : 0 < d ∧ T d := Nat.find_spec hex
            have hdmin : ∀ m, m < d → ¬ (0 < m ∧ T m) := fun m hm => Nat.find_min hex hm
            have hdvd : ∀ n, S n → d ∣ n := by
              intro n hn
              have hr : T ((n % d : ℕ) : ℤ) := by
                have h1 := hTadd _ _ (hTS n hn) (hTneg _ (hTmul (n / d) _ hd.2))
                convert h1 using 1
                have := Nat.mod_add_div n d
                have h2 : ((n % d : ℕ) : ℤ) + (d : ℤ) * ((n / d : ℕ) : ℤ) = n := by exact_mod_cast this
                linarith [mul_comm ((n / d : ℕ) : ℤ) (d : ℤ)]
              by_contra hnd
              have hpos' : 0 < n % d := Nat.pos_of_ne_zero (fun h => hnd (Nat.dvd_of_mod_eq_zero h))
              exact hdmin _ (Nat.mod_lt _ hd.1) ⟨hpos', hr⟩
            have hd1 : d = 1 := hgcd d hdvd
            have hT1 : T 1 := by have := hd.2; rw [hd1] at this; exact_mod_cast this
            obtain ⟨P, Q, hP, hQ, hPQ⟩ := hT1
            have hPQ' : P = Q + 1 := by omega
            refine ⟨Q * Q + 1, fun m hm => ?_⟩
            have hS0 : S0 m := by
              rcases Nat.eq_zero_or_pos Q with hQ0 | hQ0
              · subst hQ0
                have hP1 : P = 1 := by omega
                have := h0mul m P hP
                rwa [hP1, mul_one] at this
              · have hq : Q ≤ m / Q := by
                  rw [Nat.le_div_iff_mul_le hQ0]; nlinarith
                have hr : m % Q < Q := Nat.mod_lt _ hQ0
                have hm' : m = (m / Q - m % Q) * Q + (m % Q) * P := by
                  rw [hPQ']
                  have := Nat.div_add_mod m Q
                  have h3 : m % Q ≤ m / Q := by omega
                  zify [h3] at this ⊢
                  nlinarith
                rw [hm']
                exact h0add _ _ (h0mul _ _ hQ) (h0mul _ _ hP)
            rcases hS0 with h | h
            · omega
            · exact h
          obtain ⟨⟨B, n₀, hn₀, α₀, hα₀, hDoe⟩, -⟩ := h51_53 h51
          obtain ⟨K, hK0, hj⟩ := h51_52 h51
          have hfinP : ∀ (g : StationaryPolicy M) (t i k : ℕ), P g t i k ≠ ⊤ := fun g t i k =>
            ne_top_of_le_ne_top ENNReal.one_ne_top (hle1 g t i k)
          have hDoeE : ∀ (g : StationaryPolicy M) (i : ℕ), ENNReal.ofReal α₀ ≤ ∑ l ∈ B, P g n₀ i l := by
            intro g i
            have h := hDoe g i
            simp_rw [hnstep] at h
            calc ENNReal.ofReal α₀ ≤ ENNReal.ofReal (∑ l ∈ B, (P g n₀ i l).toReal) :=
                  ENNReal.ofReal_le_ofReal h
              _ = ∑ l ∈ B, P g n₀ i l := by
                rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)]
                exact Finset.sum_congr rfl fun l _ => ENNReal.ofReal_toReal (hfinP _ _ _ _)
          have hL4 : ∀ (g : StationaryPolicy M) (n i : ℕ), n₀ ≤ n →
              ENNReal.ofReal α₀ ≤ ∑ l ∈ B, P g n i l := by
            intro g n i hn
            obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn
            calc ENNReal.ofReal α₀ = ∑' k, P g r i k * ENNReal.ofReal α₀ := by
                  rw [ENNReal.tsum_mul_right, hMASS, one_mul]
              _ ≤ ∑' k, P g r i k * ∑ l ∈ B, P g n₀ k l :=
                  ENNReal.tsum_le_tsum fun k => by gcongr; exact hDoeE g k
              _ = ∑ l ∈ B, ∑' k, P g r i k * P g n₀ k l := by
                  rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
                  simp_rw [Finset.mul_sum]
              _ = ∑ l ∈ B, P g (n₀ + r) i l := by
                  simp_rw [hCK g n₀ r i]
          have hL3 : ∀ (g : StationaryPolicy M) (c : ℝ≥0∞) (m₀ j : ℕ), (∀ l ∈ B, c ≤ P g m₀ l j) →
              ∀ n, m₀ + n₀ ≤ n → ∀ i, c * ENNReal.ofReal α₀ ≤ P g n i j := by
            intro g c m₀ j hc n hn i
            obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (le_trans (Nat.le_add_right m₀ n₀) hn)
            have hr : n₀ ≤ r := by omega
            rw [hCK g m₀ r i j]
            calc c * ENNReal.ofReal α₀ ≤ c * ∑ l ∈ B, P g r i l := by gcongr; exact hL4 g r i hr
              _ = ∑ l ∈ B, P g r i l * c := by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => mul_comm _ _
              _ ≤ ∑ l ∈ B, P g r i l * P g m₀ l j :=
                  Finset.sum_le_sum fun l hl => by gcongr; exact hc l hl
              _ ≤ ∑' l, P g r i l * P g m₀ l j := ENNReal.sum_le_tsum B
          have hL1 : ∀ g : StationaryPolicy M, ∃ j m₀, ∀ b ∈ B, 0 < P g m₀ b j := by
            intro g
            obtain ⟨j, hjK⟩ := hj g
            have hfin : ∀ i, meanHit M g {j} i ≠ ⊤ := fun i =>
              ((hjK i).trans ENNReal.ofReal_lt_top).ne
            have hreach : ∀ b, ∃ r, 0 < P g r b j := by
              intro b
              by_contra hcon
              push_neg at hcon
              have hz : ∀ r, P g r b j = 0 := fun r => le_antisymm (hcon r) zero_le
              have heq : ∀ t, (ev g {j}ᶜ)^[t] (δ b) = (ev g Set.univ)^[t] (δ b) := by
                intro t
                induction t with
                | zero => rfl
                | succ t ih =>
                  rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
                  funext l
                  rw [hev, hev]
                  by_cases hl : l = j
                  · subst hl
                    have := hz (t+1)
                    rw [hP, Function.iterate_succ_apply', hev] at this
                    simp only [Set.mem_univ, if_true] at this
                    simp [this]
                  · simp [hl]
              have := hfin b
              rw [hR2] at this
              apply this
              simp_rw [heq, ← hP, hMASS]
              exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
            have hrec : IsRecurrentState M g j := by
              unfold IsRecurrentState
              rw [hR3]
              have hsum : ∑' t, ∑' l, (ev g {j}ᶜ)^[t] (δ j) l ≠ ⊤ := by rw [← hR2]; exact hfin j
              have ht := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hsum
              exact le_antisymm (ge_of_tendsto' ht fun t => iInf_le _ t) zero_le
            have hNT : ∃ N, ∀ m, N ≤ m → (1 ≤ m ∧ 0 < P g m j j) := by
              apply hNT0 (fun n => 1 ≤ n ∧ 0 < P g n j j)
              · rintro a b ⟨ha1, ha⟩ ⟨hb1, hb⟩
                refine ⟨by omega, ?_⟩
                rw [hCK g a b j j]
                exact lt_of_lt_of_le (ENNReal.mul_pos hb.ne' ha.ne') (ENNReal.le_tsum j)
              · intro d hd
                apply hap g j hrec d
                intro n hn hpos
                apply hd n
                refine ⟨hn, ?_⟩
                rw [hnstep] at hpos
                exact (ENNReal.toReal_pos_iff.1 hpos).1
              · intro n hn; exact hn.1
            obtain ⟨N, hN⟩ := hNT
            choose r hr using hreach
            refine ⟨j, N + B.sup r, fun b hb => ?_⟩
            have hrb : r b ≤ B.sup r := Finset.le_sup hb
            have hsplit : N + B.sup r = (N + B.sup r - r b) + r b := by omega
            rw [hsplit, hCK g _ (r b) b j]
            have h2 := (hN (N + B.sup r - r b) (by omega)).2
            exact lt_of_lt_of_le (ENNReal.mul_pos (hr b).ne' h2.ne') (ENNReal.le_tsum j)
          have hU : ∃ m, 1 ≤ m ∧ ∃ γ : ℝ≥0∞, 0 < γ ∧
              ∀ g : StationaryPolicy M, ∃ j, ∀ i, γ ≤ P g m i j := by
            by_contra hcon
            push_neg at hcon
            have hbad : ∀ n : ℕ, ∃ g : StationaryPolicy M, ∀ j, ∃ i,
                P g (n+1) i j < ((n+1 : ℕ) : ℝ≥0∞)⁻¹ :=
              fun n => hcon (n+1) (by omega) _ (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top _))
            choose fs hfs using hbad
            obtain ⟨f, φ, hφ, hconv⟩ := hK fs
            obtain ⟨j, m₀, hpos⟩ := hL1 f
            obtain ⟨c, hc⟩ : ∃ c, c = B.inf (fun b => P f m₀ b j / 2) := ⟨_, rfl⟩
            have hc0 : 0 < c := by
              rw [hc, Finset.lt_inf_iff ENNReal.zero_lt_top]
              intro b hb; exact ENNReal.half_pos (hpos b hb).ne'
            have hcα : 0 < c * ENNReal.ofReal α₀ :=
              ENNReal.mul_pos hc0.ne' (ENNReal.ofReal_pos.2 hα₀).ne'
            have hev1 : ∀ᶠ k in atTop, ∀ b ∈ B, c < P (fs (φ k)) m₀ b j := by
              rw [Filter.eventually_all_finset]
              intro b hb
              have hlim := hC (fs ∘ φ) f hconv Set.univ m₀ b j
              have hlt : c < P f m₀ b j := by
                rw [hc]
                exact lt_of_le_of_lt (Finset.inf_le hb)
                  (ENNReal.half_lt_self (hpos b hb).ne' (hfinP _ _ _ _))
              rw [hP] at hlt
              filter_upwards [hlim.eventually_const_lt hlt] with k hk
              rw [hP]; exact hk
            have hev2 : ∀ᶠ k in atTop, m₀ + n₀ ≤ φ k + 1 := by
              filter_upwards [hφ.tendsto_atTop.eventually_ge_atTop (m₀ + n₀)] with k hk
              omega
            have hev3 : ∀ᶠ k in atTop, ((φ k + 1 : ℕ) : ℝ≥0∞)⁻¹ < c * ENNReal.ofReal α₀ := by
              have h1 : Tendsto (fun k => ((φ k + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) :=
                ENNReal.tendsto_inv_nat_nhds_zero.comp
                  ((tendsto_add_atTop_nat 1).comp hφ.tendsto_atTop)
              exact h1.eventually_lt_const hcα
            obtain ⟨k, hk1, hk2, hk3⟩ := (hev1.and (hev2.and hev3)).exists
            obtain ⟨i, hi⟩ := hfs (φ k) j
            have := hL3 (fs (φ k)) c m₀ j (fun l hl => (hk1 l hl).le) (φ k + 1) hk2 i
            exact absurd (lt_of_lt_of_le (hi.trans hk3) this) (lt_irrefl _)
          obtain ⟨m, hm1, γ, hγ, hU'⟩ := hU
          refine ⟨m, hm1, (min γ 1).toReal, ?_, ?_⟩
          · exact ENNReal.toReal_pos (lt_min hγ one_pos).ne'
              (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))
          · intro g i₁ i₂
            obtain ⟨j, hjg⟩ := hU' g
            have hnn : ∀ i k, 0 ≤ nstep M g m i k := fun i k => by
              rw [hnstep]; exact ENNReal.toReal_nonneg
            have hsum : ∀ i, Summable (fun k => nstep M g m i k) := by
              intro i
              simp_rw [hnstep]
              exact ENNReal.summable_toReal (by rw [hMASS]; exact ENNReal.one_ne_top)
            have hsm : Summable (fun k => min (nstep M g m i₁ k) (nstep M g m i₂ k)) :=
              Summable.of_nonneg_of_le (fun k => le_min (hnn _ _) (hnn _ _))
                (fun k => min_le_left _ _) (hsum i₁)
            have hge : ∀ i, (min γ 1).toReal ≤ nstep M g m i j := by
              intro i; rw [hnstep]
              exact ENNReal.toReal_mono (hfinP _ _ _ _) ((min_le_left _ _).trans (hjg i))
            calc (min γ 1).toReal ≤ min (nstep M g m i₁ j) (nstep M g m i₂ j) :=
                  le_min (hge i₁) (hge i₂)
              _ ≤ ∑' k, min (nstep M g m i₁ k) (nstep M g m i₂ k) :=
                  hsm.le_tsum j (fun k _ => le_min (hnn _ _) (hnn _ _))
        have h54_55 : Assumption54 M → Assumption55 M := by
          clear hR1 hR2 hR3 hT hC hK h53_51 h54_51 h55_51 h51_53 h52_51 h51_52 h51_54
          rintro ⟨n, hn, α, hα, hscr⟩
          have hrow : ∀ z : ℕ × A, ∑' l, M.P z {l} = 1 := by
            intro z
            have := Measure.tsum_indicator_apply_singleton (M.P z) Set.univ MeasurableSet.univ
            simpa [Set.indicator_univ, measure_univ] using this
          have hmix : ∀ (w : ℕ → ℝ≥0∞) (r : ℕ → ℕ → ℝ≥0∞) (s : ℕ → ℝ≥0∞), ∑' l, w l = 1 →
              ∑' l, w l * ∑' j, min (r l j) (s j) ≤ ∑' j, min (∑' l, w l * r l j) (s j) := by
            intro w r s hw
            calc ∑' l, w l * ∑' j, min (r l j) (s j) = ∑' j, ∑' l, w l * min (r l j) (s j) := by
                  simp_rw [← ENNReal.tsum_mul_left]; exact ENNReal.tsum_comm
              _ ≤ _ := by
                refine ENNReal.tsum_le_tsum fun j => le_min ?_ ?_
                · exact ENNReal.tsum_le_tsum fun l => by gcongr; exact min_le_left _ _
                · calc ∑' l, w l * min (r l j) (s j) ≤ ∑' l, w l * s j :=
                        ENNReal.tsum_le_tsum fun l => by gcongr; exact min_le_right _ _
                    _ = s j := by rw [ENNReal.tsum_mul_right, hw, one_mul]
          have hcontr : ∀ (a b : ℕ → ℝ≥0∞) (Q : ℕ → ℕ → ℝ≥0∞) (c : ℝ≥0∞),
              ∑' k, a k = 1 → ∑' k, b k = 1 → (∀ k, ∑' j, Q k j = 1) →
              (∀ k k', c ≤ ∑' j, min (Q k j) (Q k' j)) →
              ∑' k, min (a k) (b k) + (1 - ∑' k, min (a k) (b k)) * c ≤
                ∑' j, min (∑' k, a k * Q k j) (∑' k, b k * Q k j) := by
            intro a b Q c ha hb hQ hc
            have hov1 : ∑' k, min (a k) (b k) ≤ 1 := ha ▸ ENNReal.tsum_le_tsum fun k => min_le_left _ _
            have hovt : ∑' k, min (a k) (b k) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hov1
            have hda : ∀ k, a k = (a k - b k) + min (a k) (b k) := fun k => (tsub_add_min).symm
            have hdb : ∀ k, b k = (b k - a k) + min (a k) (b k) := fun k => by
              rw [min_comm]; exact (tsub_add_min).symm
            have hsa : ∑' k, (a k - b k) = 1 - ∑' k, min (a k) (b k) := by
              refine ENNReal.eq_sub_of_add_eq hovt ?_
              rw [← ha, ← ENNReal.tsum_add]; exact tsum_congr fun k => (hda k).symm
            have hsb : ∑' k, (b k - a k) = 1 - ∑' k, min (a k) (b k) := by
              refine ENNReal.eq_sub_of_add_eq hovt ?_
              rw [← hb, ← ENNReal.tsum_add]; exact tsum_congr fun k => (hdb k).symm
            generalize hd : 1 - ∑' k, min (a k) (b k) = d at hsa hsb ⊢
            have hQa : ∀ j, ∑' k, a k * Q k j =
                ∑' k, min (a k) (b k) * Q k j + ∑' k, (a k - b k) * Q k j := by
              intro j; rw [← ENNReal.tsum_add]
              refine tsum_congr fun k => ?_; rw [← add_mul, add_comm, ← hda k]
            have hQb : ∀ j, ∑' k, b k * Q k j =
                ∑' k, min (a k) (b k) * Q k j + ∑' k, (b k - a k) * Q k j := by
              intro j; rw [← ENNReal.tsum_add]
              refine tsum_congr fun k => ?_; rw [← add_mul, add_comm, ← hdb k]
            have hmQ : ∑' j, ∑' k, min (a k) (b k) * Q k j = ∑' k, min (a k) (b k) := by
              rw [ENNReal.tsum_comm]; simp_rw [ENNReal.tsum_mul_left, hQ, mul_one]
            have hkey : d * c ≤ ∑' j, min (∑' k, (a k - b k) * Q k j) (∑' k, (b k - a k) * Q k j) := by
              by_cases hd0 : d = 0
              · rw [hd0, zero_mul]; exact bot_le
              have hdt : d ≠ ⊤ := by
                rw [← hd]; exact ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
              rw [← ENNReal.mul_le_mul_iff_right hd0 hdt]
              have hmono : Monotone (fun x : ℝ≥0∞ => d * x) := fun _ _ h => mul_le_mul_of_nonneg_left h bot_le
              calc d * (d * c) = ∑' k, ∑' k', (a k - b k) * ((b k' - a k') * c) := by
                    rw [show d * (d * c) = (∑' k, (a k - b k)) * ((∑' k', (b k' - a k')) * c) by
                      rw [hsa, hsb]]
                    rw [← ENNReal.tsum_mul_right]
                    refine tsum_congr fun k => ?_
                    rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
                _ ≤ ∑' k, ∑' k', (a k - b k) * ((b k' - a k') * ∑' j, min (Q k j) (Q k' j)) :=
                    ENNReal.tsum_le_tsum fun k => ENNReal.tsum_le_tsum fun k' => by
                      gcongr; exact hc k k'
                _ = ∑' k, ∑' k', ∑' j, (a k - b k) * (b k' - a k') * min (Q k j) (Q k' j) := by
                    refine tsum_congr fun k => tsum_congr fun k' => ?_
                    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
                    exact tsum_congr fun j => by ring
                _ = ∑' k, ∑' j, ∑' k', (a k - b k) * (b k' - a k') * min (Q k j) (Q k' j) :=
                    tsum_congr fun k => ENNReal.tsum_comm
                _ = ∑' j, ∑' k, ∑' k', (a k - b k) * (b k' - a k') * min (Q k j) (Q k' j) :=
                    ENNReal.tsum_comm
                _ ≤ ∑' j, d * min (∑' k, (a k - b k) * Q k j) (∑' k, (b k - a k) * Q k j) := by
                    refine ENNReal.tsum_le_tsum fun j => ?_
                    rw [hmono.map_min]
                    refine le_min ?_ ?_
                    · calc _ ≤ ∑' k, ∑' k', (a k - b k) * (b k' - a k') * Q k j :=
                            ENNReal.tsum_le_tsum fun k => ENNReal.tsum_le_tsum fun k' => by
                              gcongr; exact min_le_left _ _
                        _ = d * ∑' k, (a k - b k) * Q k j := by
                            rw [← hsb, ← ENNReal.tsum_mul_left]
                            refine tsum_congr fun k => ?_
                            rw [← ENNReal.tsum_mul_right]
                            exact tsum_congr fun k' => by ring
                    · calc _ ≤ ∑' k, ∑' k', (a k - b k) * (b k' - a k') * Q k' j :=
                            ENNReal.tsum_le_tsum fun k => ENNReal.tsum_le_tsum fun k' => by
                              gcongr; exact min_le_right _ _
                        _ = d * ∑' k', (b k' - a k') * Q k' j := by
                            rw [← hsa, ← ENNReal.tsum_mul_right]
                            refine tsum_congr fun k => ?_
                            rw [← ENNReal.tsum_mul_left]
                            exact tsum_congr fun k' => by ring
                _ = d * ∑' j, min (∑' k, (a k - b k) * Q k j) (∑' k, (b k - a k) * Q k j) :=
                    ENNReal.tsum_mul_left
            calc ∑' k, min (a k) (b k) + d * c
                ≤ ∑' j, ∑' k, min (a k) (b k) * Q k j +
                    ∑' j, min (∑' k, (a k - b k) * Q k j) (∑' k, (b k - a k) * Q k j) := by
                  rw [hmQ]; exact add_le_add le_rfl hkey
              _ = ∑' j, min (∑' k, a k * Q k j) (∑' k, b k * Q k j) := by
                  rw [← ENNReal.tsum_add]
                  refine tsum_congr fun j => ?_
                  rw [hQa, hQb, min_add_add_left]
          refine ⟨n, hn, α, hα, fun f => ?_⟩
          obtain ⟨E, hE⟩ : ∃ E : ℕ → ℕ → ℕ → ℝ≥0∞, ∀ m i, E m i = (ev f Set.univ)^[m] (δ i) :=
            ⟨_, fun _ _ => rfl⟩
          have hev1 : ∀ v j, ev f Set.univ v j = ∑' k, v k * M.P (k, f.1 k) {j} := by
            intro v j; rw [hev]; simp
          have hEs : ∀ b l j, E (b + 1) l j = ∑' k, E b l k * M.P (k, f.1 k) {j} := by
            intro b l j; simp only [hE, Function.iterate_succ_apply', hev1]
          have hlin : ∀ b v j, (ev f Set.univ)^[b] v j = ∑' l, v l * E b l j := by
            intro b
            induction b with
            | zero => intro v j; simp [hE, hδ]
            | succ b ih =>
              intro v j
              calc (ev f Set.univ)^[b + 1] v j
                  = ∑' k, ((ev f Set.univ)^[b] v k) * M.P (k, f.1 k) {j} := by
                    rw [Function.iterate_succ_apply', hev1]
                _ = ∑' k, (∑' l, v l * E b l k) * M.P (k, f.1 k) {j} := by simp_rw [ih]
                _ = ∑' k, ∑' l, v l * (E b l k * M.P (k, f.1 k) {j}) := by
                    refine tsum_congr fun k => ?_
                    rw [← ENNReal.tsum_mul_right]; exact tsum_congr fun l => by ring
                _ = ∑' l, v l * E (b + 1) l j := by
                    rw [ENNReal.tsum_comm]
                    refine tsum_congr fun l => ?_
                    rw [ENNReal.tsum_mul_left, hEs]
          have hCK : ∀ a b i j, E (a + b) i j = ∑' l, E a i l * E b l j := by
            intro a b i j
            rw [hE, add_comm, Function.iterate_add_apply, hlin, hE]
          have hmass : ∀ m i, ∑' j, E m i j = 1 := by
            intro m
            induction m with
            | zero => intro i; simp [hE, hδ]
            | succ m ih =>
              intro i
              simp_rw [hEs]
              rw [ENNReal.tsum_comm]
              simp_rw [ENNReal.tsum_mul_left, hrow, mul_one]
              exact ih i
          have hle1 : ∀ m i j, E m i j ≤ 1 := fun m i j => hmass m i ▸ ENNReal.le_tsum j
          have hne : ∀ m i j, E m i j ≠ ⊤ := fun m i j => ne_top_of_le_ne_top ENNReal.one_ne_top (hle1 m i j)
          have hovle : ∀ a b : ℕ → ℝ≥0∞, ∑' j, a j = 1 → ∑' j, min (a j) (b j) ≤ 1 :=
            fun a b ha => ha ▸ ENNReal.tsum_le_tsum fun j => min_le_left _ _
          have hovne : ∀ m i m' i', ∑' j, min (E m i j) (E m' i' j) ≠ ⊤ := fun m i m' i' =>
            ne_top_of_le_ne_top ENNReal.one_ne_top (hovle _ _ (hmass m i))
          have hconv : ∀ k k', ENNReal.ofReal α ≤ ∑' j, min (E n k j) (E n k' j) := by
            intro k k'
            have h := hscr f k k'
            simp only [hR0, ← hE] at h
            have hm : ∀ j, min (E n k j).toReal (E n k' j).toReal = (min (E n k j) (E n k' j)).toReal :=
              fun j => (ENNReal.toReal_min (hne _ _ _) (hne _ _ _)).symm
            simp only [hm] at h
            rw [← ENNReal.tsum_toReal_eq (fun j => ne_top_of_le_ne_top (hne n k j) (min_le_left _ _))] at h
            exact (ENNReal.ofReal_le_iff_le_toReal (hovne _ _ _ _)).2 h
          have hα1 : α ≤ 1 := by
            have h := (hconv 0 0).trans (hovle _ _ (hmass n 0))
            exact ENNReal.ofReal_le_one.1 h
          have hgap : ∀ q r i i', 1 - (∑' j, min (E (q * n + r) i j) (E (q * n + r) i' j)).toReal ≤
              (1 - α) ^ q := by
            intro q
            induction q with
            | zero => intro r i i'; simp only [pow_zero]; linarith [ENNReal.toReal_nonneg (a := ∑' j, min (E (0 * n + r) i j) (E (0 * n + r) i' j))]
            | succ q ih =>
              intro r i i'
              have hq : (q + 1) * n + r = (q * n + r) + n := by ring
              rw [hq]
              have ih' := ih r i i'
              obtain ⟨m, hm⟩ : ∃ m, m = q * n + r := ⟨_, rfl⟩
              rw [← hm] at ih' ⊢
              have h := hcontr (E m i) (E m i') (fun k j => E n k j) (ENNReal.ofReal α) (hmass m i)
                (hmass m i') (hmass n) hconv
              simp only [← hCK] at h
              have h2 := ENNReal.toReal_mono (hovne _ _ _ _) h
              have hx := hovle (E m i) (E m i') (hmass m i)
              rw [ENNReal.toReal_add (hovne _ _ _ _) (ENNReal.mul_ne_top (ne_top_of_le_ne_top
                  ENNReal.one_ne_top tsub_le_self) ENNReal.ofReal_ne_top), ENNReal.toReal_mul,
                ENNReal.toReal_sub_of_le hx ENNReal.one_ne_top, ENNReal.toReal_one,
                ENNReal.toReal_ofReal hα.le] at h2
              generalize (∑' j, min (E m i j) (E m i' j)).toReal = x at h2 ih'
              generalize (∑' j, min (E (m + n) i j) (E (m + n) i' j)).toReal = y at h2 ⊢
              have h1a : 0 ≤ 1 - α := by linarith
              have := mul_le_mul_of_nonneg_right ih' h1a
              rw [pow_succ]
              nlinarith
          have hgap' : ∀ m i i', 1 - (∑' j, min (E m i j) (E m i' j)).toReal ≤ (1 - α) ^ (m / n) := by
            intro m i i'
            have := hgap (m / n) (m % n) i i'
            rwa [Nat.div_add_mod'] at this
          have hmixb : ∀ m k i i', 1 - (∑' j, min (E m i j) (E (k + m) i' j)).toReal ≤
              (1 - α) ^ (m / n) := by
            intro m k i i'
            set c := ENNReal.ofReal (1 - (1 - α) ^ (m / n)) with hc
            have hcl : ∀ l, c ≤ ∑' j, min (E m l j) (E m i j) := fun l =>
              (ENNReal.ofReal_le_iff_le_toReal (hovne _ _ _ _)).2 (by linarith [hgap' m l i])
            have h := hmix (E k i') (fun l j => E m l j) (E m i) (hmass k i')
            have h3 : c ≤ ∑' j, min (E m i j) (E (k + m) i' j) := by
              calc c = ∑' l, E k i' l * c := by rw [ENNReal.tsum_mul_right, hmass, one_mul]
                _ ≤ ∑' l, E k i' l * ∑' j, min (E m l j) (E m i j) :=
                    ENNReal.tsum_le_tsum fun l => mul_le_mul_of_nonneg_left (hcl l) bot_le
                _ ≤ _ := h
                _ = _ := by
                    refine tsum_congr fun j => ?_
                    rw [min_comm, hCK]
            have := (ENNReal.ofReal_le_iff_le_toReal (hovne _ _ _ _)).1 h3
            linarith
          have htv : ∀ a b : ℕ → ℝ≥0∞, ∑' j, a j = 1 → ∑' j, b j = 1 →
              Summable (fun j => |(a j).toReal - (b j).toReal|) ∧
              ∑' j, |(a j).toReal - (b j).toReal| = 2 * (1 - (∑' j, min (a j) (b j)).toReal) := by
            intro a b ha hb
            have hat : ∀ j, a j ≠ ⊤ := fun j =>
              ne_top_of_le_ne_top ENNReal.one_ne_top (ha ▸ ENNReal.le_tsum j)
            have hbt : ∀ j, b j ≠ ⊤ := fun j =>
              ne_top_of_le_ne_top ENNReal.one_ne_top (hb ▸ ENNReal.le_tsum j)
            have sa : Summable (fun j => (a j).toReal) := ENNReal.summable_toReal (by rw [ha]; simp)
            have sb : Summable (fun j => (b j).toReal) := ENNReal.summable_toReal (by rw [hb]; simp)
            have hmt : ∑' j, min (a j) (b j) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hovle a b ha)
            have sm : Summable (fun j => (min (a j) (b j)).toReal) := ENNReal.summable_toReal hmt
            have hpt : ∀ j, |(a j).toReal - (b j).toReal| =
                (a j).toReal + (b j).toReal - 2 * (min (a j) (b j)).toReal := by
              intro j
              rw [ENNReal.toReal_min (hat j) (hbt j)]
              rcases le_total (a j).toReal (b j).toReal with h | h
              · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
              · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring
            simp_rw [hpt]
            refine ⟨(sa.add sb).sub (sm.mul_left 2), ?_⟩
            rw [(sa.add sb).tsum_sub (sm.mul_left 2), sa.tsum_add sb, sm.tsum_mul_left,
              ← ENNReal.tsum_toReal_eq hat, ← ENNReal.tsum_toReal_eq hbt,
              ← ENNReal.tsum_toReal_eq (fun j => ne_top_of_le_ne_top (hat j) (min_le_left _ _)), ha, hb]
            simp; ring
          have hn0 : 0 < n := hn
          have h1a : 0 ≤ 1 - α := by linarith
          have h1a' : 1 - α < 1 := by linarith
          have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one h1a h1a'
          have hcau : ∀ j, CauchySeq (fun m => (E m 0 j).toReal) := by
            intro j
            rw [Metric.cauchySeq_iff']
            intro ε hε
            obtain ⟨q, hq⟩ := (hpow.eventually (gt_mem_nhds (half_pos hε))).exists
            refine ⟨q * n, fun m' hm' => ?_⟩
            obtain ⟨k, rfl⟩ : ∃ k, m' = k + q * n := ⟨m' - q * n, by omega⟩
            rw [Real.dist_eq, abs_sub_comm]
            obtain ⟨hs, heq⟩ := htv (E (q * n) 0) (E (k + q * n) 0) (hmass _ _) (hmass _ _)
            have h1 : |(E (q * n) 0 j).toReal - (E (k + q * n) 0 j).toReal| ≤
                ∑' j, |(E (q * n) 0 j).toReal - (E (k + q * n) 0 j).toReal| :=
              hs.le_tsum j (fun _ _ => abs_nonneg _)
            have h2 := hmixb (q * n) k 0 0
            rw [Nat.mul_div_cancel q hn0] at h2
            linarith
          choose η hη using fun j => cauchySeq_tendsto_of_complete (hcau j)
          have hbound : ∀ m i, Summable (fun j => |(E m i j).toReal - η j|) ∧
              ∑' j, |(E m i j).toReal - η j| ≤ 2 * (1 - α) ^ (m / n) := by
            intro m i
            have hF : ∀ F : Finset ℕ, ∑ j ∈ F, |(E m i j).toReal - η j| ≤ 2 * (1 - α) ^ (m / n) := by
              intro F
              have ht : Tendsto (fun k => ∑ j ∈ F, |(E m i j).toReal - (E (k + m) 0 j).toReal|) atTop
                  (𝓝 (∑ j ∈ F, |(E m i j).toReal - η j|)) :=
                tendsto_finsetSum _ fun j _ =>
                  (tendsto_const_nhds.sub ((tendsto_add_atTop_iff_nat m).2 (hη j))).abs
              refine le_of_tendsto' ht fun k => ?_
              obtain ⟨hs, heq⟩ := htv (E m i) (E (k + m) 0) (hmass _ _) (hmass _ _)
              have h1 := hs.sum_le_tsum F (fun _ _ => abs_nonneg _)
              have h2 := hmixb m k i 0
              linarith
            exact ⟨summable_of_sum_le (fun _ => abs_nonneg _) hF, Real.tsum_le_of_sum_le
              (fun _ => abs_nonneg _) hF⟩
          have hη0 : ∀ j, 0 ≤ η j := fun j => ge_of_tendsto' (hη j) fun _ => ENNReal.toReal_nonneg
          have hpsum : ∀ m i, Summable (fun j => (E m i j).toReal) ∧ ∑' j, (E m i j).toReal = 1 := by
            intro m i
            refine ⟨ENNReal.summable_toReal (by rw [hmass]; simp), ?_⟩
            rw [← ENNReal.tsum_toReal_eq (hne m i), hmass]; simp
          have hηF : ∀ F : Finset ℕ, ∑ j ∈ F, η j ≤ 1 := by
            intro F
            refine le_of_tendsto' (tendsto_finsetSum F fun j _ => hη j) fun m => ?_
            rw [← (hpsum m 0).2]
            exact (hpsum m 0).1.sum_le_tsum F (fun _ _ => ENNReal.toReal_nonneg)
          have hηs : Summable η := summable_of_sum_le hη0 hηF
          have hηle : ∑' j, η j ≤ 1 := Real.tsum_le_of_sum_le hη0 hηF
          have hηge : 1 ≤ ∑' j, η j := by
            have hq : ∀ q : ℕ, 1 - 2 * (1 - α) ^ q ≤ ∑' j, η j := by
              intro q
              obtain ⟨hs, hb⟩ := hbound (q * n) 0
              rw [Nat.mul_div_cancel q hn0] at hb
              have h1 : ∑' j, ((E (q * n) 0 j).toReal - η j) ≤ ∑' j, |(E (q * n) 0 j).toReal - η j| :=
                ((hpsum _ _).1.sub hηs).tsum_le_tsum (fun j => le_abs_self _) hs
              rw [(hpsum _ _).1.tsum_sub hηs, (hpsum _ _).2] at h1
              linarith
            have ht : Tendsto (fun q : ℕ => 1 - 2 * (1 - α) ^ q) atTop (𝓝 (1 - 2 * 0)) :=
              tendsto_const_nhds.sub (hpow.const_mul 2)
            rw [mul_zero, sub_zero] at ht
            exact le_of_tendsto' ht hq
          refine ⟨η, hη0, (hηs.hasSum_iff).2 (le_antisymm hηle hηge), fun i m _ => ?_⟩
          simp only [hR0, ← hE]
          exact (hbound m i).2
        -- ===== assembly =====
        refine ⟨⟨h51_52, h52_51⟩, ⟨fun h => h51_53 (h52_51 h), fun h => h51_52 (h53_51 h)⟩, ?_⟩
        intro hap
        exact ⟨⟨h51_54 hap, h54_51⟩, ⟨fun h => h54_55 (h51_54 hap h), h55_51⟩⟩
