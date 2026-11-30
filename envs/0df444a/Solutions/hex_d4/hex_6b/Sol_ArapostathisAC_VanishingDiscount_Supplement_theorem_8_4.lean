-- Prove2me | solution 1 for ArapostathisAC.VanishingDiscount.Supplement.theorem_8_4
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:17:02.98439+00:00
-- url     : https://prove2.me/submissions/f1ec1490-dfa8-49d9-9cbb-f76f0b385979

import Mathlib
import Definitions.hex_c4.hex_f6.Def_ArapostathisAC_VanishingDiscount_CMP
import Definitions.hex_d2.hex_fd.Def_ArapostathisAC_VanishingDiscount_StationaryChain
import Definitions.hex_42.hex_4e.Def_ArapostathisAC_VanishingDiscount_Supplement_Occupation

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
open ArapostathisAC.VanishingDiscount

open ArapostathisAC
open ArapostathisAC.VanishingDiscount
open ArapostathisAC.VanishingDiscount.Supplement

/-- Theorem 8.4 (p. 335), corrected converse. Model of §8 (`S = ℕ`, common compact metric `A`,
irreducibility under every `f ∈ Π_SR`), with `I_R` compact and `m ≥ 1` costs `c_i ∈ C_b(S × A)`.
Any `f ∈ Π_SSR` minimizing `∑_i λ_i ∫ c_i dη̂(f)` over `Π_SSR` for some `λ_i > 0` is Pareto optimal.
Conversely, any Pareto optimal `f̄ ∈ Π_SSR` minimizes this functional for some `λ_i ≥ 0`, not
all zero. -/
theorem solution {A : Type*} [MetricSpace A] [CompactSpace A] [SecondCountableTopology A]
    [MeasurableSpace A] [BorelSpace A]
    (M : CMP A) (hstd : StandingConvex M)
    (hcpt : IsCompact {μ : ProbabilityMeasure (ℕ × A) | (μ : Measure (ℕ × A)) ∈ occR M})
    (m : ℕ) (hm : 0 < m) (cs : Fin m → ℕ × A → ℝ) (hcs : ∀ i, Continuous (cs i))
    (hcsb : ∀ i, ∃ C, ∀ p, |cs i p| ≤ C) :
    (∀ μ ∈ occR M, ∀ lam : Fin m → ℝ, (∀ i, 0 < lam i) →
      (∀ μ' ∈ occR M, ∑ i, lam i * ∫ p, cs i p ∂μ ≤ ∑ i, lam i * ∫ p, cs i p ∂μ') →
      IsParetoOccupation M cs μ) ∧
    (∀ μ ∈ occR M, IsParetoOccupation M cs μ →
      ∃ lam : Fin m → ℝ, (∀ i, 0 ≤ lam i) ∧ lam ≠ 0 ∧
        ∀ μ' ∈ occR M, ∑ i, lam i * ∫ p, cs i p ∂μ ≤ ∑ i, lam i * ∫ p, cs i p ∂μ') := by
          classical
          obtain ⟨hU, hirr⟩ := hstd
          -- the one-step kernel on state-action pairs under a stationary randomized rule
          have hTm : ∀ T : Set ℕ, MeasurableSet (Prod.fst ⁻¹' Tᶜ : Set (ℕ × A)) :=
            fun T => (MeasurableSet.of_discrete (s := Tᶜ)).preimage measurable_fst
          -- F_path: forward recursion of the taboo-restricted marginals of the path measure
          have F_path : ∀ (φ : RandRule M) (T : Set ℕ) (k n : ℕ),
              ((pathMeasure M φ.toPolicy k).restrict {ω | ∀ t, 1 ≤ t → t ≤ n → (ω t).1 ∉ T}).map
                (fun ω => ω n) =
              (fun ν : Measure (ℕ × A) =>
                (Kernel.restrict (M.P ⊗ₖ (φ.kernel.comap Prod.snd measurable_snd)) (hTm T)) ∘ₘ ν)^[n]
                ((Measure.dirac k).prod (φ.rule k)) := by
            intro φ T k n
            have hφ : ∀ i, IsProbabilityMeasure (φ.rule i) := φ.isProb
            have hstep : ∀ t (h : Π _ : Finset.Iic t, ℕ × A), stepKernel M φ.toPolicy t h =
                (M.P ⊗ₖ (φ.kernel.comap Prod.snd measurable_snd)) (lastPair t h) := by
              intro t h
              ext s hs
              rw [Kernel.compProd_apply hs]
              have i1 : IsMarkovKernel (M.P.comap (lastPair (A := A) t) (measurable_pi_apply _)) :=
                Kernel.IsMarkovKernel.comap _ _
              have i2 : IsMarkovKernel ((φ.toPolicy.rule (t + 1)).comap
                  (fun p : (Π _ : Finset.Iic t, ℕ × A) × ℕ => (histFin t p.1, p.2))
                  (((measurable_histFin t).comp measurable_fst).prodMk measurable_snd)) :=
                Kernel.IsMarkovKernel.comap _ _
              exact Kernel.compProd_apply (κ := M.P.comap (lastPair t) (measurable_pi_apply _))
                (η := (φ.toPolicy.rule (t + 1)).comap (fun p => (histFin t p.1, p.2))
                  (((measurable_histFin t).comp measurable_fst).prodMk measurable_snd)) hs h
            haveI : IsProbabilityMeasure (initMeasure φ.toPolicy k) :=
              Measure.isProbabilityMeasure_map measurable_prodMk_left.aemeasurable
            have h0 : (pathMeasure M φ.toPolicy k).map (fun ω => ω 0) =
                (Measure.dirac k).prod (φ.rule k) := by
              have e1 : (pathMeasure M φ.toPolicy k).map (Preorder.frestrictLe 0) =
                  (initMeasure φ.toPolicy k).map (MeasurableEquiv.piUnique _).symm := by
                rw [pathMeasure, Kernel.trajMeasure, Measure.map_comp _ _ (Preorder.measurable_frestrictLe 0),
                  Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp]
              have e2 : (fun ω : ℕ → ℕ × A => ω 0) =
                  (fun x : Π _ : Finset.Iic 0, ℕ × A => x ⟨0, Finset.mem_Iic.2 le_rfl⟩) ∘
                    Preorder.frestrictLe 0 := rfl
              have hg : Measurable (fun x : Π _ : Finset.Iic 0, ℕ × A => x ⟨0, Finset.mem_Iic.2 le_rfl⟩) :=
                measurable_pi_apply _
              rw [e2, ← Measure.map_map hg (Preorder.measurable_frestrictLe 0), e1,
                Measure.map_map hg (MeasurableEquiv.measurable _)]
              rw [Measure.dirac_prod]
              have e3 : ((fun x : Π _ : Finset.Iic 0, ℕ × A => x ⟨0, Finset.mem_Iic.2 le_rfl⟩) ∘
                  (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 => ℕ × A)).symm) = id := by
                funext x; rfl
              rw [e3, Measure.map_id]
              rfl
            induction n with
            | zero =>
              have hS : {ω : ℕ → ℕ × A | ∀ t, 1 ≤ t → t ≤ 0 → (ω t).1 ∉ T} = Set.univ := by
                ext ω
                simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
                intro t h1 h2
                omega
              rw [hS, Measure.restrict_univ, h0]
              rfl
            | succ n ih =>
              rw [Function.iterate_succ_apply', ← ih]
              ext B hB
              let H : Set (Π _ : Finset.Iic n, ℕ × A) := {h | ∀ t : Finset.Iic n, 1 ≤ t.1 → (h t).1 ∉ T}
              have hH : MeasurableSet H := by
                have : H = ⋂ t : Finset.Iic n, {h | 1 ≤ t.1 → (h t).1 ∉ T} := by
                  ext h
                  simp only [H, Set.mem_ofPred_eq, Set.mem_iInter]
                rw [this]
                refine MeasurableSet.iInter fun t => ?_
                by_cases ht : 1 ≤ t.1
                · simp only [ht, true_implies]
                  exact (hTm T).preimage (measurable_pi_apply t)
                · simp only [ht, false_implies, Set.ofPred_true, MeasurableSet.univ]
              have hSn : {ω : ℕ → ℕ × A | ∀ t, 1 ≤ t → t ≤ n → (ω t).1 ∉ T} =
                  Preorder.frestrictLe n ⁻¹' H := by
                ext ω
                simp only [H, Set.mem_ofPred_eq, Set.mem_preimage, Preorder.frestrictLe_apply]
                constructor
                · intro h t ht
                  exact h t.1 ht (Finset.mem_Iic.1 t.2)
                · intro h t h1 h2
                  exact h ⟨t, Finset.mem_Iic.2 h2⟩ h1
              have hC : MeasurableSet (B ∩ Prod.fst ⁻¹' Tᶜ) := hB.inter (hTm T)
              have hSn1 : (fun ω : ℕ → ℕ × A => ω (n + 1)) ⁻¹' B ∩
                  {ω | ∀ t, 1 ≤ t → t ≤ n + 1 → (ω t).1 ∉ T} =
                  (fun x => (Preorder.frestrictLe n x, x (n + 1))) ⁻¹' (H ×ˢ (B ∩ Prod.fst ⁻¹' Tᶜ)) := by
                ext ω
                simp only [H, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod,
                  Preorder.frestrictLe_apply, Set.mem_compl_iff]
                constructor
                · rintro ⟨hb, h⟩
                  exact ⟨fun t ht => h t.1 ht (Nat.le_succ_of_le (Finset.mem_Iic.1 t.2)), hb,
                    h (n + 1) (Nat.succ_pos n) le_rfl⟩
                · rintro ⟨h, hb, hT⟩
                  refine ⟨hb, fun t h1 h2 => ?_⟩
                  rcases Nat.lt_or_ge t (n + 1) with h3 | h3
                  · exact h ⟨t, Finset.mem_Iic.2 (Nat.lt_succ_iff.1 h3)⟩ h1
                  · have : t = n + 1 := le_antisymm h2 h3
                    subst this
                    exact hT
              have hg : Measurable (fun x : ℕ → ℕ × A => (Preorder.frestrictLe n x, x (n + 1))) :=
                (Preorder.measurable_frestrictLe n).prodMk (measurable_pi_apply _)
              have hm1 : Measurable (fun ω : ℕ → ℕ × A => ω (n + 1)) := measurable_pi_apply (n + 1)
              have hmn : Measurable (fun ω : ℕ → ℕ × A => ω n) := measurable_pi_apply n
              rw [Measure.map_apply hm1 hB, Measure.restrict_apply (hm1 hB), hSn1,
                ← Measure.map_apply hg (hH.prod hC), pathMeasure,
                ← Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure,
                Measure.compProd_apply_prod hH hC,
                setLIntegral_map hH ((Kernel.measurable_coe _ hC)) (Preorder.measurable_frestrictLe n),
                Measure.bind_apply hB (Kernel.aemeasurable _),
                lintegral_map (Kernel.measurable_coe _ hB) hmn, ← hSn]
              refine lintegral_congr fun ω => ?_
              rw [hstep, Kernel.restrict_apply' _ _ _ hB]
              rfl
          have F_one : ∀ (φ : RandRule M) (i j : ℕ),
              pathMeasure M φ.toPolicy i {ω | (ω 1).1 = j} = ∫⁻ a, M.P (i, a) {j} ∂(φ.rule i) := by
            intro φ i j
            have hφ : ∀ i, IsProbabilityMeasure (φ.rule i) := φ.isProb
            have h1 := F_path φ ∅ i 1
            have hS : {ω : ℕ → ℕ × A | ∀ t, 1 ≤ t → t ≤ 1 → (ω t).1 ∉ (∅ : Set ℕ)} = Set.univ := by
              ext ω
              simp only [Set.mem_ofPred_eq, Set.mem_univ, Set.notMem_empty, not_false_eq_true,
                implies_true]
            rw [hS, Measure.restrict_univ, Function.iterate_one] at h1
            have hm1 : Measurable (fun ω : ℕ → ℕ × A => ω 1) := measurable_pi_apply 1
            have hj : MeasurableSet (Prod.fst ⁻¹' {j} : Set (ℕ × A)) :=
              (MeasurableSet.singleton j).preimage measurable_fst
            have e : {ω : ℕ → ℕ × A | (ω 1).1 = j} = (fun ω => ω 1) ⁻¹' (Prod.fst ⁻¹' {j}) := rfl
            rw [e, ← Measure.map_apply hm1 hj, h1, Measure.bind_apply hj (Kernel.aemeasurable _),
              Measure.dirac_prod, lintegral_map (Kernel.measurable_coe _ hj) measurable_prodMk_left]
            refine lintegral_congr fun a => ?_
            rw [Kernel.restrict_apply' _ _ _ hj, Set.compl_empty, Set.preimage_univ, Set.inter_univ]
            exact (Kernel.fst_apply' _ _ (MeasurableSet.singleton j)).symm.trans
              (by rw [Kernel.fst_compProd])
          -- F_stable: Kac + positivity
          have F_stable : ∀ (φ : RandRule M) (μ : Measure (ℕ × A)), IsProbabilityMeasure μ →
              (∀ j, ∫⁻ p, M.P p {j} ∂μ = μ ({j} ×ˢ Set.univ)) →
              (∀ i, μ.restrict ({i} ×ˢ Set.univ) =
                μ ({i} ×ˢ Set.univ) • (Measure.dirac i).prod (φ.rule i)) →
              IsStableR M φ ∧ (∀ i, 0 < μ ({i} ×ˢ Set.univ)) ∧
              ∀ i, μ ({i} ×ˢ Set.univ) • Measure.sum (fun n => (fun ν : Measure (ℕ × A) =>
                (Kernel.restrict (M.P ⊗ₖ (φ.kernel.comap Prod.snd measurable_snd))
                  (hTm {i})) ∘ₘ ν)^[n] ((Measure.dirac i).prod (φ.rule i))) ≤ μ := by
            clear F_one hU
            intro φ μ hμ hinv hstr
            have hSm : ∀ j : ℕ, MeasurableSet ({j} ×ˢ Set.univ : Set (ℕ × A)) :=
              fun j => (MeasurableSet.singleton j).prod MeasurableSet.univ
            set K := M.P ⊗ₖ (φ.kernel.comap Prod.snd measurable_snd) with hK
            have hKapp : ∀ p B, MeasurableSet B →
                K p B = ∑' j, M.P p {j} * φ.rule j (Prod.mk j ⁻¹' B) := by
              intro p B hB
              rw [hK, Kernel.compProd_apply hB, lintegral_countable']
              congr 1; ext j
              rw [Kernel.comap_apply, mul_comm]
              rfl
            have hdp : ∀ (j : ℕ) B, MeasurableSet B →
                ((Measure.dirac j).prod (φ.rule j)) B = φ.rule j (Prod.mk j ⁻¹' B) := by
              intro j B hB
              have := φ.isProb j
              rw [Measure.dirac_prod, Measure.map_apply measurable_prodMk_left hB]
            have hμdec : ∀ B, MeasurableSet B →
                μ B = ∑' j, μ ({j} ×ˢ Set.univ) * φ.rule j (Prod.mk j ⁻¹' B) := by
              intro B hB
              have hU : (⋃ j : ℕ, B ∩ ({j} ×ˢ Set.univ)) = B := by
                ext p; simp
              conv_lhs => rw [← hU]
              rw [measure_iUnion]
              · congr 1; ext j
                rw [← Measure.restrict_apply hB, hstr j, Measure.smul_apply, hdp j B hB, smul_eq_mul]
              · intro j k hjk
                refine Set.disjoint_left.2 (fun p hp hq => hjk ?_)
                simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_singleton_iff] at hp hq
                rw [← hp.2.1, ← hq.2.1]
              · exact fun j => hB.inter (hSm j)
            have hKinv : K ∘ₘ μ = μ := by
              ext B hB
              rw [Measure.bind_apply hB (Kernel.aemeasurable _), hμdec B hB]
              simp_rw [hKapp _ B hB]
              rw [lintegral_tsum (fun j => ((Kernel.measurable_coe M.P
                (MeasurableSet.singleton j)).mul_const _).aemeasurable)]
              congr 1; ext j
              rw [lintegral_mul_const _ (Kernel.measurable_coe M.P (MeasurableSet.singleton j)), hinv j]
            have hmono : ∀ (κ : Kernel (ℕ × A) (ℕ × A)) (ν ν' : Measure (ℕ × A)), ν ≤ ν' →
                κ ∘ₘ ν ≤ κ ∘ₘ ν' := by
              intro κ ν ν' h
              refine Measure.le_iff.2 fun s hs => ?_
              rw [Measure.bind_apply hs (Kernel.aemeasurable _), Measure.bind_apply hs (Kernel.aemeasurable _)]
              exact lintegral_mono' h le_rfl
            have hWle : ∀ (T : Set ℕ) (ν : Measure (ℕ × A)), (K.restrict (hTm T)) ∘ₘ ν ≤ K ∘ₘ ν := by
              intro T ν
              refine Measure.le_iff.2 fun s hs => ?_
              rw [Measure.bind_apply hs (Kernel.aemeasurable _), Measure.bind_apply hs (Kernel.aemeasurable _)]
              refine lintegral_mono fun p => ?_
              rw [Kernel.restrict_apply]
              exact Measure.le_iff'.1 Measure.restrict_le_self s
            have hitmono : ∀ (T : Set ℕ) (n : ℕ) (ν ν' : Measure (ℕ × A)), ν ≤ ν' →
                (fun ν => (K.restrict (hTm T)) ∘ₘ ν)^[n] ν ≤
                  (fun ν => (K.restrict (hTm T)) ∘ₘ ν)^[n] ν' := by
              intro T n
              induction n with
              | zero => intro ν ν' h; exact h
              | succ n ih =>
                intro ν ν' h
                rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
                exact hmono _ _ _ (ih ν ν' h)
            have hitle : ∀ (T : Set ℕ) (n : ℕ), (fun ν => (K.restrict (hTm T)) ∘ₘ ν)^[n] μ ≤ μ := by
              intro T n
              induction n with
              | zero => exact le_rfl
              | succ n ih =>
                rw [Function.iterate_succ_apply']
                calc _ ≤ K ∘ₘ ((fun ν => (K.restrict (hTm T)) ∘ₘ ν)^[n] μ) := hWle T _
                  _ ≤ K ∘ₘ μ := hmono _ _ _ ih
                  _ = μ := hKinv
            have hitsmul : ∀ (T : Set ℕ) (n : ℕ) (c : ℝ≥0∞) (ν : Measure (ℕ × A)),
                (fun ν => (K.restrict (hTm T)) ∘ₘ ν)^[n] (c • ν) =
                  c • (fun ν => (K.restrict (hTm T)) ∘ₘ ν)^[n] ν := by
              intro T n c ν
              induction n with
              | zero => rfl
              | succ n ih =>
                rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, Measure.comp_smul]
            have hpos : ∀ i, 0 < μ ({i} ×ˢ Set.univ) := by
              intro i
              by_contra h0
              have h0 : μ ({i} ×ˢ Set.univ) = 0 := le_antisymm (not_lt.1 h0) bot_le
              obtain ⟨k, hk⟩ : ∃ k, μ ({k} ×ˢ Set.univ) ≠ 0 := by
                by_contra hall
                push Not at hall
                have := hμdec Set.univ MeasurableSet.univ
                simp [hall] at this
              obtain ⟨n, hn⟩ := hirr φ k i
              have e := F_path φ ∅ k n
              have hset : {ω : ℕ → ℕ × A | ∀ t, 1 ≤ t → t ≤ n → (ω t).1 ∉ (∅ : Set ℕ)} = Set.univ :=
                Set.eq_univ_of_forall fun ω t _ _ => Set.notMem_empty _
              rw [hset, Measure.restrict_univ] at e
              have h1 : pathMeasure M φ.toPolicy k {ω | (ω n).1 = i} =
                  ((fun ν => (K.restrict (hTm ∅)) ∘ₘ ν)^[n] ((Measure.dirac k).prod (φ.rule k)))
                    ({i} ×ˢ Set.univ) := by
                rw [← e, Measure.map_apply (measurable_pi_apply n) (hSm i)]
                congr 1; ext ω; simp
              have h2 : μ ({k} ×ˢ Set.univ) • (Measure.dirac k).prod (φ.rule k) ≤ μ := by
                rw [← hstr k]; exact Measure.restrict_le_self
              have h3 := hitmono ∅ n _ _ h2
              rw [hitsmul] at h3
              have h4 := Measure.le_iff'.1 (h3.trans (hitle ∅ n)) ({i} ×ˢ Set.univ)
              rw [Measure.smul_apply, smul_eq_mul, ← h1, h0] at h4
              exact absurd (le_zero_iff.1 h4) (mul_ne_zero hk hn.ne')
            have hkac : ∀ i, μ ({i} ×ˢ Set.univ) • Measure.sum (fun n => (fun ν : Measure (ℕ × A) =>
                (K.restrict (hTm {i})) ∘ₘ ν)^[n] ((Measure.dirac i).prod (φ.rule i))) ≤ μ := by
              intro i
              have hWμ : (K.restrict (hTm {i})) ∘ₘ μ = μ.restrict (Prod.fst ⁻¹' {i}ᶜ) := by
                ext B hB
                rw [Measure.bind_apply hB (Kernel.aemeasurable _), Measure.restrict_apply hB]
                simp_rw [Kernel.restrict_apply' K (hTm {i}) _ hB]
                rw [← Measure.bind_apply (hB.inter (hTm {i})) (Kernel.aemeasurable _), hKinv]
              have hcompl : (Prod.fst ⁻¹' {i}ᶜ : Set (ℕ × A))ᶜ = {i} ×ˢ Set.univ := by
                ext p; simp
              have hbase : μ = (K.restrict (hTm {i})) ∘ₘ μ +
                  μ ({i} ×ˢ Set.univ) • (Measure.dirac i).prod (φ.rule i) := by
                rw [hWμ, ← hstr i, ← hcompl, Measure.restrict_add_restrict_compl (hTm {i})]
              have hstep : ∀ n, (fun ν => (K.restrict (hTm {i})) ∘ₘ ν)^[n] μ =
                  (fun ν => (K.restrict (hTm {i})) ∘ₘ ν)^[n + 1] μ + μ ({i} ×ˢ Set.univ) •
                    (fun ν => (K.restrict (hTm {i})) ∘ₘ ν)^[n] ((Measure.dirac i).prod (φ.rule i)) := by
                intro n
                induction n with
                | zero => exact hbase
                | succ n ih =>
                  rw [Function.iterate_succ_apply' _ n μ, ih, Measure.comp_add, Measure.comp_smul,
                    Function.iterate_succ_apply' _ (n + 1) μ,
                    Function.iterate_succ_apply' _ n ((Measure.dirac i).prod (φ.rule i))]
              have hsum : ∀ N, μ = (fun ν => (K.restrict (hTm {i})) ∘ₘ ν)^[N] μ + μ ({i} ×ˢ Set.univ) •
                  ∑ n ∈ Finset.range N,
                    (fun ν => (K.restrict (hTm {i})) ∘ₘ ν)^[n] ((Measure.dirac i).prod (φ.rule i)) := by
                intro N
                induction N with
                | zero => simp
                | succ N ih =>
                  calc μ = _ := ih
                    _ = _ := by rw [hstep N, Finset.sum_range_succ, smul_add]; abel
              refine Measure.le_iff.2 fun B hB => ?_
              rw [Measure.smul_apply, Measure.sum_apply _ hB, smul_eq_mul, ← ENNReal.tsum_mul_left]
              refine ENNReal.tsum_le_of_sum_range_le fun N => ?_
              have h := congrArg (fun m : Measure (ℕ × A) => m B) (hsum N)
              simp only [Measure.add_apply, Measure.smul_apply, Measure.coe_finsetSum,
                Finset.sum_apply, smul_eq_mul] at h
              rw [h, Finset.mul_sum]
              exact le_add_self
            refine ⟨?_, hpos, hkac⟩
            intro i
            set Av : ℕ → Set (ℕ → ℕ × A) :=
              fun n => {ω | ∀ t, 1 ≤ t → t ≤ n → (ω t).1 ∉ ({i} : Set ℕ)} with hAv
            have hAvm : ∀ n, MeasurableSet (Av n) := by
              intro n
              have : Av n = ⋂ t, ⋂ (_ : 1 ≤ t), ⋂ (_ : t ≤ n),
                  (fun ω : ℕ → ℕ × A => (ω t).1) ⁻¹' ({i}ᶜ) := by
                ext ω; simp [hAv]
              rw [this]
              exact MeasurableSet.iInter fun t => MeasurableSet.iInter fun _ => MeasurableSet.iInter
                fun _ => (measurable_fst.comp (measurable_pi_apply t)) (MeasurableSet.singleton i).compl
            have hτ : ∀ ω, ((returnTime i ω : ℕ∞) : ℝ≥0∞) ≤ ∑' n, (Av n).indicator 1 ω := by
              intro ω
              by_cases h : ∀ N, ω ∈ Av N
              · have : ∑' n, (Av n).indicator (1 : (ℕ → ℕ × A) → ℝ≥0∞) ω = ∑' _ : ℕ, (1 : ℝ≥0∞) := by
                  congr 1; ext n; exact Set.indicator_of_mem (h n) _
                rw [this, ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero]; exact le_top
              · push Not at h
                obtain ⟨N, hN, hlt⟩ : ∃ N, ω ∉ Av N ∧ ∀ n < N, ω ∈ Av n :=
                  ⟨Nat.find h, Nat.find_spec h, fun n hn => by simpa using Nat.find_min h hn⟩
                simp only [hAv, Set.mem_ofPred_eq, not_forall, Set.mem_singleton_iff, not_not] at hN
                obtain ⟨t, ht1, htN, hti⟩ := hN
                have h1 : (returnTime i ω : ℕ∞) ≤ (t : ℕ∞) :=
                  iInf_le (fun s : {t : ℕ // 1 ≤ t ∧ (ω t).1 = i} => (s.1 : ℕ∞)) ⟨t, ht1, hti⟩
                have h2 : (returnTime i ω : ℕ∞) ≤ (N : ℕ∞) :=
                  h1.trans (by exact_mod_cast htN)
                calc ((returnTime i ω : ℕ∞) : ℝ≥0∞) ≤ (N : ℝ≥0∞) := by
                      rw [← ENat.toENNReal_coe]; exact ENat.toENNReal_le.2 h2
                  _ = ∑ n ∈ Finset.range N, (Av n).indicator 1 ω := by
                      rw [Finset.sum_congr rfl (fun n hn =>
                        Set.indicator_of_mem (hlt n (Finset.mem_range.1 hn)) _)]
                      simp
                  _ ≤ _ := ENNReal.sum_le_tsum _
            have hterm : ∀ n, ∫⁻ ω, (Av n).indicator 1 ω ∂(pathMeasure M φ.toPolicy i) =
                ((fun ν => (K.restrict (hTm {i})) ∘ₘ ν)^[n] ((Measure.dirac i).prod (φ.rule i)))
                  Set.univ := by
              intro n
              rw [lintegral_indicator_one (hAvm n), ← F_path φ {i} i n,
                Measure.map_apply (measurable_pi_apply n) MeasurableSet.univ,
                Set.preimage_univ, Measure.restrict_apply_univ]
            have hle := Measure.le_iff'.1 (hkac i) Set.univ
            rw [Measure.smul_apply, Measure.sum_apply _ MeasurableSet.univ, smul_eq_mul,
              measure_univ] at hle
            refine ne_top_of_le_ne_top ?_ (lintegral_mono hτ)
            rw [lintegral_tsum (fun n => (measurable_one.indicator (hAvm n)).aemeasurable),
              tsum_congr hterm]
            intro htop
            rw [htop, ENNReal.mul_top (hpos i).ne'] at hle
            exact absurd hle (by simp)
          -- characterizations
          have F_occ : (∀ (ψ : RandRule M) (η : ℕ → ℝ) (j : ℕ),
                occ ψ η ({j} ×ˢ Set.univ) = ENNReal.ofReal (η j)) ∧
              (∀ (ψ : RandRule M) (η : ℕ → ℝ) (j : ℕ), ∫⁻ p, M.P p {j} ∂(occ ψ η) =
                  ∑' i, ENNReal.ofReal (η i) * ∫⁻ a, M.P (i, a) {j} ∂(ψ.rule i)) ∧
              (∀ (ψ : RandRule M) (i j : ℕ), ∫⁻ a, M.P (i, a) {j} ∂(ψ.rule i) ≠ ⊤) := by
            clear F_path F_one F_stable hirr hU
            refine ⟨fun ψ η j => ?_, fun ψ η j => ?_, fun ψ i j => ?_⟩
            · rw [occ, Measure.sum_apply _ ((MeasurableSet.singleton j).prod MeasurableSet.univ),
                tsum_eq_single j]
              · haveI := ψ.isProb j
                rw [Measure.smul_apply, Measure.prod_prod, Measure.dirac_apply_of_mem (Set.mem_singleton j),
                  measure_univ, one_mul, smul_eq_mul, mul_one]
              · intro i hi
                haveI := ψ.isProb i
                rw [Measure.smul_apply, Measure.prod_prod,
                  Measure.dirac_apply' _ (MeasurableSet.singleton j),
                  Set.indicator_of_notMem (show i ∉ ({j} : Set ℕ) from hi), zero_mul, smul_zero]
            · rw [occ, lintegral_sum_measure]
              congr 1; ext i
              haveI := ψ.isProb i
              rw [lintegral_smul_measure, Measure.dirac_prod,
                lintegral_map (M.P.measurable_coe (MeasurableSet.singleton j)) measurable_prodMk_left,
                smul_eq_mul]
            · haveI := ψ.isProb i
              refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
              calc ∫⁻ a, M.P (i, a) {j} ∂(ψ.rule i) ≤ ∫⁻ _, 1 ∂(ψ.rule i) :=
                    lintegral_mono fun a => prob_le_one
                _ = 1 := by rw [lintegral_const, measure_univ, one_mul]
          have F_fwd : ∀ (ψ : RandRule M) (η : ℕ → ℝ), IsInvariantProb M ψ η →
              IsProbabilityMeasure (occ ψ η) ∧
              ∀ j, ∫⁻ p, M.P p {j} ∂(occ ψ η) = occ ψ η ({j} ×ˢ Set.univ) := by
            clear F_path F_stable hirr hU
            intro ψ η ⟨h0, h1, h2⟩
            refine ⟨⟨?_⟩, fun j => ?_⟩
            · rw [occ, Measure.sum_apply _ MeasurableSet.univ]
              have : ∀ i, (ENNReal.ofReal (η i) • (Measure.dirac i).prod (ψ.rule i)) Set.univ =
                  ENNReal.ofReal (η i) := by
                intro i
                haveI := ψ.isProb i
                rw [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
              simp only [this]
              rw [← ENNReal.ofReal_tsum_of_nonneg h0 h1.summable, h1.tsum_eq, ENNReal.ofReal_one]
            · rw [F_occ.2.1, F_occ.1, ← (h2 j).tsum_eq,
                ENNReal.ofReal_tsum_of_nonneg (fun i => mul_nonneg (h0 i) ENNReal.toReal_nonneg)
                  (h2 j).summable]
              congr 1; ext i
              rw [ENNReal.ofReal_mul (h0 i), F_one, ENNReal.ofReal_toReal (F_occ.2.2 ψ i j)]
          have F_recon : ∀ (φ : RandRule M) (μ : Measure (ℕ × A)), IsProbabilityMeasure μ →
              (∀ j, ∫⁻ p, M.P p {j} ∂μ = μ ({j} ×ˢ Set.univ)) →
              (∀ i, μ.restrict ({i} ×ˢ Set.univ) =
                μ ({i} ×ˢ Set.univ) • (Measure.dirac i).prod (φ.rule i)) →
              IsStableR M φ ∧ IsInvariantProb M φ (fun i => (μ ({i} ×ˢ Set.univ)).toReal) ∧
                μ = occ φ (fun i => (μ ({i} ×ˢ Set.univ)).toReal) := by
            clear F_path F_fwd hirr hU
            intro φ μ hμ hμj hst
            have hsl : ∀ j : ℕ, MeasurableSet (({j} : Set ℕ) ×ˢ (Set.univ : Set A)) :=
              fun j => (MeasurableSet.singleton j).prod MeasurableSet.univ
            have hTR : ∀ g : ℕ → ℝ≥0∞, ∑' i, g i ≠ ⊤ →
                HasSum (fun i => (g i).toReal) (∑' i, g i).toReal := fun g hg => by
              rw [ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top hg)]
              exact ENNReal.hasSum_toReal hg
            have hU1 : (⋃ i, ({i} : Set ℕ) ×ˢ (Set.univ : Set A)) = Set.univ := by
              ext p; simp
            have hdisj : Pairwise (Function.onFun Disjoint fun i : ℕ => ({i} : Set ℕ) ×ˢ (Set.univ : Set A)) :=
              fun i k hik => Set.disjoint_left.mpr fun p hp hq => hik ((Set.mem_singleton_iff.mp hp.1).symm.trans
                (Set.mem_singleton_iff.mp hq.1))
            have heq : μ = occ φ (fun i => (μ ({i} ×ˢ Set.univ)).toReal) := by
              conv_lhs => rw [← Measure.restrict_univ (μ := μ), ← hU1, Measure.restrict_iUnion hdisj hsl]
              rw [occ]; congr 1; ext1 i; rw [hst i, ENNReal.ofReal_toReal (measure_ne_top _ _)]
            refine ⟨(F_stable φ μ hμ hμj hst).1, ⟨fun j => ENNReal.toReal_nonneg, ?_, fun j => ?_⟩, heq⟩
            · have hsum : ∑' i, μ ({i} ×ˢ Set.univ) = 1 := by
                rw [← measure_iUnion hdisj hsl, hU1, measure_univ]
              have h2 := hTR (fun i => μ ({i} ×ˢ Set.univ)) (by rw [hsum]; exact ENNReal.one_ne_top)
              rwa [hsum, ENNReal.toReal_one] at h2
            · have h : ∑' i, ENNReal.ofReal ((μ ({i} ×ˢ Set.univ)).toReal) *
                    ∫⁻ a, M.P (i, a) {j} ∂(φ.rule i) =
                  ENNReal.ofReal ((μ ({j} ×ˢ Set.univ)).toReal) := by
                rw [← F_occ.2.1, ← F_occ.1 φ (fun i => (μ ({i} ×ˢ Set.univ)).toReal) j, ← heq]
                exact hμj j
              have h2 := hTR _ (by rw [h]; exact ENNReal.ofReal_ne_top)
              rw [h, ENNReal.toReal_ofReal ENNReal.toReal_nonneg] at h2
              have hf : (fun i => (μ ({i} ×ˢ Set.univ)).toReal *
                    (pathMeasure M φ.toPolicy i {ω | (ω 1).1 = j}).toReal) =
                  fun i => (ENNReal.ofReal ((μ ({i} ×ˢ Set.univ)).toReal) *
                    ∫⁻ a, M.P (i, a) {j} ∂(φ.rule i)).toReal := by
                funext i
                rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ENNReal.toReal_nonneg, F_one]
              rw [hf]; exact h2
          have F_charR : ∀ μ : Measure (ℕ × A), μ ∈ occR M ↔
              (IsProbabilityMeasure μ ∧ ∀ j, ∫⁻ p, M.P p {j} ∂μ = μ ({j} ×ˢ Set.univ)) := by
            clear F_path F_one F_stable F_occ hirr
            intro μ
            constructor
            · rintro ⟨φ, -, η, hη, rfl⟩
              exact F_fwd φ η hη
            · rintro ⟨hμ, hμj⟩
              obtain ⟨a0⟩ : Nonempty A := ⟨(M.U_nonempty 0).some⟩
              let ρ : ℕ → Measure A := fun i => if μ ({i} ×ˢ Set.univ) = 0 then Measure.dirac a0 else
                (μ ({i} ×ˢ Set.univ))⁻¹ • (μ.restrict ({i} ×ˢ Set.univ)).map Prod.snd
              have hρ : ∀ i, IsProbabilityMeasure (ρ i) := by
                intro i
                by_cases h : μ ({i} ×ˢ Set.univ) = 0
                · simp only [ρ, if_pos h]; infer_instance
                · simp only [ρ, if_neg h]
                  constructor
                  rw [Measure.smul_apply, Measure.map_apply measurable_snd MeasurableSet.univ,
                    Set.preimage_univ, Measure.restrict_apply_univ, smul_eq_mul,
                    ENNReal.inv_mul_cancel h (measure_ne_top _ _)]
              let φ : RandRule M := ⟨ρ, hρ, fun i => by rw [hU i, Set.compl_univ, measure_empty]⟩
              have hst : ∀ i, μ.restrict ({i} ×ˢ Set.univ) =
                  μ ({i} ×ˢ Set.univ) • (Measure.dirac i).prod (φ.rule i) := by
                intro i
                haveI := hρ i
                by_cases h : μ ({i} ×ˢ Set.univ) = 0
                · rw [h, zero_smul]; exact Measure.restrict_eq_zero.mpr h
                · ext S hS
                  rw [Measure.smul_apply, Measure.dirac_prod, Measure.map_apply measurable_prodMk_left hS]
                  show _ = μ ({i} ×ˢ Set.univ) • ρ i _
                  simp only [ρ, if_neg h]
                  rw [Measure.smul_apply, Measure.map_apply measurable_snd (measurable_prodMk_left hS),
                    smul_eq_mul, smul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel h (measure_ne_top _ _),
                    one_mul, Measure.restrict_apply hS,
                    Measure.restrict_apply (measurable_snd (measurable_prodMk_left hS))]
                  congr 1
                  ext ⟨k, b⟩
                  simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ,
                    and_true, Set.mem_preimage]
                  constructor <;> rintro ⟨h1, rfl⟩ <;> exact ⟨h1, rfl⟩
              obtain ⟨h1, h2, h3⟩ := F_recon φ μ hμ hμj hst
              exact ⟨φ, h1, _, h2, h3⟩
          have hprob : ∀ μ ∈ occR M, IsProbabilityMeasure μ := fun μ hμ => ((F_charR μ).1 hμ).1
          have hconv : ∀ x ∈ occR M, ∀ y ∈ occR M, ∀ a b : ℝ≥0∞, a + b = 1 → a • x + b • y ∈ occR M := by
            clear F_path F_one F_stable hirr
            intro x hx y hy a b hab
            rw [F_charR] at hx hy ⊢
            obtain ⟨hx1, hx2⟩ := hx
            obtain ⟨hy1, hy2⟩ := hy
            refine ⟨⟨?_⟩, fun j => ?_⟩
            · rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, measure_univ, measure_univ,
                smul_eq_mul, smul_eq_mul, mul_one, mul_one, hab]
            · rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, hx2 j, hy2 j,
                Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
          clear F_path F_one F_stable F_occ F_fwd F_recon F_charR hirr hTm
          clear hcpt
          refine ⟨?_, ?_⟩
          · intro μ _ lam hlam hmin μ' hμ' hle i
            have h1 := hmin μ' hμ'
            have hsum : ∑ j, lam j * (∫ p, cs j p ∂μ - ∫ p, cs j p ∂μ') ≤ 0 := by
              simp only [mul_sub, Finset.sum_sub_distrib]; linarith
            have hnn : ∀ j ∈ Finset.univ, 0 ≤ lam j * (∫ p, cs j p ∂μ - ∫ p, cs j p ∂μ') :=
              fun j _ => mul_nonneg (hlam j).le (sub_nonneg.2 (hle j))
            have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1
              (le_antisymm hsum (Finset.sum_nonneg hnn)) i (Finset.mem_univ i)
            rcases mul_eq_zero.1 h0 with h | h
            · exact absurd h (hlam i).ne'
            · linarith
          · intro μ0 hμ0 hpar
            -- the vector of costs
            let v : Measure (ℕ × A) → (Fin m → ℝ) := fun μ i => ∫ p, cs i p ∂μ
            have hint : ∀ μ ∈ occR M, ∀ i, Integrable (cs i) μ := by
              intro μ hμ i
              haveI := hprob μ hμ
              obtain ⟨C, hC⟩ := hcsb i
              exact Integrable.of_bound (hcs i).aestronglyMeasurable C
                (Filter.Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hC p)
            have hvconv : ∀ x ∈ occR M, ∀ y ∈ occR M, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
                ∃ z ∈ occR M, v z = t • v x + (1 - t) • v y := by
              intro x hx y hy t ht0 ht1
              refine ⟨ENNReal.ofReal t • x + ENNReal.ofReal (1 - t) • y,
                hconv x hx y hy _ _ ?_, ?_⟩
              · rw [← ENNReal.ofReal_add ht0 (by linarith)]; simp
              · funext i
                simp only [v, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
                rw [integral_add_measure ((hint x hx i).smul_measure ENNReal.ofReal_ne_top)
                  ((hint y hy i).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure,
                  integral_smul_measure, ENNReal.toReal_ofReal ht0,
                  ENNReal.toReal_ofReal (by linarith), smul_eq_mul, smul_eq_mul]
            let W : Set (Fin m → ℝ) := {w | ∃ μ ∈ occR M, v μ ≤ w}
            let K : Set (Fin m → ℝ) := Set.pi Set.univ fun i => Set.Iio (v μ0 i)
            have hWc : Convex ℝ W := by
              intro x hx y hy a b ha hb hab
              obtain ⟨μ1, h1, hle1⟩ := hx
              obtain ⟨μ2, h2, hle2⟩ := hy
              obtain ⟨z, hz, hvz⟩ := hvconv μ1 h1 μ2 h2 a ha (by linarith)
              refine ⟨z, hz, fun i => ?_⟩
              have e : b = 1 - a := by linarith
              subst e
              have := congrFun hvz i
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
              rw [this]
              have := hle1 i; have := hle2 i
              nlinarith
            have hKc : Convex ℝ K := convex_pi fun i _ => convex_Iio _
            have hKo : IsOpen K := isOpen_set_pi Set.finite_univ fun i _ => isOpen_Iio
            have hdisj : Disjoint K W := by
              rw [Set.disjoint_left]
              rintro w hwK ⟨μ', hμ', hle⟩
              have hlt : ∀ i, v μ' i < v μ0 i := fun i => lt_of_le_of_lt (hle i) (hwK i (Set.mem_univ _))
              have := hpar μ' hμ' (fun i => (hlt i).le) ⟨0, hm⟩
              exact (hlt ⟨0, hm⟩).ne this
            obtain ⟨f, u, hfK, hfW⟩ := geometric_hahn_banach_open hKc hKo hWc hdisj
            let lam : Fin m → ℝ := fun i => f (Pi.single i 1)
            have hf : ∀ w, f w = ∑ i, lam i * w i := by
              intro w
              have := LinearMap.pi_apply_eq_sum_univ (f : (Fin m → ℝ) →ₗ[ℝ] ℝ) w
              rw [show (f : (Fin m → ℝ) →ₗ[ℝ] ℝ) w = f w from rfl] at this
              rw [this]
              refine Finset.sum_congr rfl fun i _ => ?_
              simp only [lam, smul_eq_mul]
              rw [mul_comm]
              congr 1
              show f _ = f _
              congr 1
              funext j
              simp [Pi.single_apply, eq_comm]
            have hv0W : v μ0 ∈ W := ⟨μ0, hμ0, le_rfl⟩
            have hKpt : ∀ (s : ℝ) (i : Fin m), 0 ≤ s →
                f (v μ0 - (fun _ => 1) - s • Pi.single i 1) < u := by
              intro s i hs
              apply hfK
              intro j _
              simp only [Set.mem_Iio, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
              have : 0 ≤ s * (Pi.single i (1:ℝ) : Fin m → ℝ) j := by
                rw [Pi.single_apply]; split_ifs <;> simp [hs]
              linarith
            have hu0 : u ≤ f (v μ0) := hfW _ hv0W
            have hlin : ∀ (s : ℝ) (i : Fin m), f (v μ0 - (fun _ => 1) - s • Pi.single i 1) =
                f (v μ0) - ∑ j, lam j - s * lam i := by
              intro s i
              rw [map_sub, map_sub, map_smul, smul_eq_mul, hf (fun _ => 1)]
              simp [lam]
            have hlam0 : ∀ i, 0 ≤ lam i := by
              intro i
              by_contra hneg
              push Not at hneg
              have h := hKpt ((|∑ j, lam j| + 1) / (-lam i)) i (by
                apply div_nonneg (by positivity); linarith)
              rw [hlin] at h
              have e : (|∑ j, lam j| + 1) / (-lam i) * lam i = -(|∑ j, lam j| + 1) := by
                rw [div_mul_eq_mul_div, div_eq_iff (by linarith)]
                ring
              rw [e] at h
              have := le_abs_self (∑ j, lam j)
              linarith
            have hL : 0 ≤ ∑ j, lam j := Finset.sum_nonneg fun j _ => hlam0 j
            have hfu : f (v μ0) ≤ u := by
              by_contra hgt
              push Not at hgt
              have hK' : f (v μ0 - ((f (v μ0) - u) / (∑ j, lam j + 1)) • (fun _ => (1:ℝ))) < u := by
                apply hfK
                intro j _
                simp only [Set.mem_Iio, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_one]
                have : 0 < (f (v μ0) - u) / (∑ j, lam j + 1) := div_pos (by linarith) (by linarith)
                linarith
              rw [map_sub, map_smul, smul_eq_mul, hf (fun _ => 1)] at hK'
              simp only [mul_one] at hK'
              have h3 : (f (v μ0) - u) / (∑ j, lam j + 1) * ∑ j, lam j < f (v μ0) - u := by
                rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
                nlinarith
              linarith
            refine ⟨lam, hlam0, ?_, ?_⟩
            · intro hz
              have h := hKpt 0 ⟨0, hm⟩ le_rfl
              rw [hlin, hz] at h
              simp at h
              linarith
            · intro μ' hμ'
              have h1 := hfW (v μ') ⟨μ', hμ', le_rfl⟩
              have h2 := hf (v μ')
              have h3 := hf (v μ0)
              simp only [v] at h2 h3
              linarith
