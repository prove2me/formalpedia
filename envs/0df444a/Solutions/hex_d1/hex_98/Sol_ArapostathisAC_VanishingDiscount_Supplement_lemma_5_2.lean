-- Prove2me | solution 1 for ArapostathisAC.VanishingDiscount.Supplement.lemma_5_2
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:14:55.21096+00:00
-- url     : https://prove2.me/submissions/1371b223-eedc-430d-a8a4-db4fbffdfbc5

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

/-- Lemma 5.2 (p. 311), under the standing assumptions of §5.3. The sets `I_R` and `I_D` are
closed in `𝒫(S × A)` (weak topology); also, `I_R` is convex and has its extreme points in `I_D`. -/
theorem solution {A : Type*} [MetricSpace A] [CompactSpace A] [SecondCountableTopology A]
    [MeasurableSpace A] [BorelSpace A]
    (M : CMP A) (hstd : StandingConvex M) :
    IsClosed {μ : ProbabilityMeasure (ℕ × A) | (μ : Measure (ℕ × A)) ∈ occR M} ∧
    IsClosed {μ : ProbabilityMeasure (ℕ × A) | (μ : Measure (ℕ × A)) ∈ occD M} ∧
    Convex ℝ≥0∞ (occR M) ∧ Set.extremePoints ℝ≥0∞ (occR M) ⊆ occD M := by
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
      have F_charD : ∀ μ : Measure (ℕ × A), μ ∈ occD M ↔
          ((IsProbabilityMeasure μ ∧ ∀ j, ∫⁻ p, M.P p {j} ∂μ = μ ({j} ×ˢ Set.univ)) ∧
            ∀ i, ∃ a, μ ({i} ×ˢ {a}ᶜ) = 0) := by
        clear F_path F_one F_stable F_occ hirr F_charR
        intro μ
        constructor
        · rintro ⟨g, -, η, hη, rfl⟩
          refine ⟨F_fwd _ η hη, fun i => ⟨g.1 i, ?_⟩⟩
          rw [occ, Measure.sum_apply _
            ((MeasurableSet.singleton i).prod (MeasurableSet.singleton (g.1 i)).compl)]
          refine ENNReal.tsum_eq_zero.mpr fun k => ?_
          rw [show (RandRule.ofDet g).rule k = Measure.dirac (g.1 k) from rfl, Measure.smul_apply,
            Measure.prod_prod]
          by_cases hk : k = i
          · subst hk
            rw [Measure.dirac_apply' _ (MeasurableSet.singleton (g.1 k)).compl,
              Set.indicator_of_notMem (show g.1 k ∉ ({g.1 k} : Set A)ᶜ from fun h => h (Set.mem_singleton _)), mul_zero, smul_zero]
          · rw [Measure.dirac_apply' _ (MeasurableSet.singleton i),
              Set.indicator_of_notMem (show k ∉ ({i} : Set ℕ) from hk), zero_mul, smul_zero]
        · rintro ⟨⟨hμ, hμj⟩, ha⟩
          choose a ha using ha
          let g : StationaryPolicy M := ⟨a, fun i => by rw [hU i]; trivial⟩
          have hst : ∀ i, μ.restrict ({i} ×ˢ Set.univ) =
              μ ({i} ×ˢ Set.univ) • (Measure.dirac i).prod ((RandRule.ofDet g).rule i) := by
            intro i
            rw [show (RandRule.ofDet g).rule i = Measure.dirac (a i) from rfl,
              Measure.dirac_prod_dirac]
            ext S hS
            rw [Measure.restrict_apply hS, Measure.smul_apply, Measure.dirac_apply' _ hS, smul_eq_mul]
            by_cases hm : (i, a i) ∈ S
            · rw [Set.indicator_of_mem hm, Pi.one_apply, mul_one]
              apply le_antisymm (measure_mono Set.inter_subset_right)
              calc μ ({i} ×ˢ Set.univ) ≤ μ (S ∩ ({i} ×ˢ Set.univ) ∪ {i} ×ˢ {a i}ᶜ) := by
                    refine measure_mono fun p hp => ?_
                    rcases p with ⟨k, b⟩
                    obtain ⟨hk, -⟩ := hp
                    rw [Set.mem_singleton_iff] at hk
                    subst hk
                    by_cases hb : b = a k
                    · left; subst hb; exact ⟨hm, Set.mem_singleton k, trivial⟩
                    · right; exact ⟨Set.mem_singleton k, hb⟩
                _ ≤ μ (S ∩ ({i} ×ˢ Set.univ)) + μ ({i} ×ˢ {a i}ᶜ) := measure_union_le _ _
                _ = μ (S ∩ ({i} ×ˢ Set.univ)) := by rw [ha i, add_zero]
            · rw [Set.indicator_of_notMem hm, mul_zero]
              refine measure_mono_null (fun p hp => ?_) (ha i)
              rcases p with ⟨k, b⟩
              obtain ⟨hpS, hk, -⟩ := hp
              rw [Set.mem_singleton_iff] at hk
              subst hk
              refine ⟨Set.mem_singleton k, fun hb => hm ?_⟩
              rw [Set.mem_singleton_iff] at hb
              rw [← hb]; exact hpS
          obtain ⟨h1, h2, h3⟩ := F_recon _ μ hμ hμj hst
          exact ⟨g, h1, _, h2, h3⟩
      have G1 : IsClosed {μ : ProbabilityMeasure (ℕ × A) | (μ : Measure (ℕ × A)) ∈ occR M} := by
        clear F_path F_one F_stable hirr
        have hPc : ∀ j : ℕ, Continuous (fun p : ℕ × A => (M.P p {j}).toReal) := fun j =>
          continuous_prod_of_discrete_left.mpr fun i => by
            have h := M.P_cont i j
            rw [hU i, continuousOn_univ] at h
            exact h
        have hPb : ∀ (j : ℕ) (p : ℕ × A), ‖(M.P p {j}).toReal‖ ≤ 1 := fun j p => by
          rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
          exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)
        have hIc : ∀ j : ℕ, Continuous (fun p : ℕ × A => if p.1 = j then (1:ℝ) else 0) := fun j =>
          (continuous_of_discreteTopology (f := fun i : ℕ => if i = j then (1:ℝ) else 0)).comp
            continuous_fst
        have hIb : ∀ (j : ℕ) (p : ℕ × A), ‖(if p.1 = j then (1:ℝ) else 0)‖ ≤ 1 := fun j p => by
          split_ifs <;> simp
        let f : ℕ → BoundedContinuousFunction (ℕ × A) NNReal := fun j =>
          (BoundedContinuousFunction.ofNormedAddCommGroup _ (hPc j) 1 (hPb j)).nnrealPart
        let g : ℕ → BoundedContinuousFunction (ℕ × A) NNReal := fun j =>
          (BoundedContinuousFunction.ofNormedAddCommGroup _ (hIc j) 1 (hIb j)).nnrealPart
        have hf : ∀ (j : ℕ) (p : ℕ × A), ((f j p : NNReal) : ℝ≥0∞) = M.P p {j} := fun j p => by
          change ENNReal.ofReal ((M.P p {j}).toReal) = _
          exact ENNReal.ofReal_toReal (measure_ne_top _ _)
        have hg : ∀ (j : ℕ) (p : ℕ × A), ((g j p : NNReal) : ℝ≥0∞) =
            Set.indicator ({j} ×ˢ Set.univ) 1 p := fun j p => by
          change ENNReal.ofReal (if p.1 = j then (1:ℝ) else 0) = _
          by_cases h : p.1 = j
          · rw [if_pos h, Set.indicator_of_mem (by exact ⟨h, trivial⟩), ENNReal.ofReal_one]; rfl
          · rw [if_neg h, Set.indicator_of_notMem (by exact fun h' => h h'.1), ENNReal.ofReal_zero]
        have hset : {μ : ProbabilityMeasure (ℕ × A) | (μ : Measure (ℕ × A)) ∈ occR M} =
            ⋂ j, {μ : ProbabilityMeasure (ℕ × A) | ∫⁻ p, (f j p : ℝ≥0∞) ∂(μ : Measure (ℕ × A)) =
              ∫⁻ p, (g j p : ℝ≥0∞) ∂(μ : Measure (ℕ × A))} := by
          ext μ
          rw [Set.mem_iInter, Set.mem_ofPred_eq, F_charR]
          have e : ∀ j, (∫⁻ p, (f j p : ℝ≥0∞) ∂(μ : Measure (ℕ × A)) =
              ∫⁻ p, (g j p : ℝ≥0∞) ∂(μ : Measure (ℕ × A))) ↔
              (∫⁻ p, M.P p {j} ∂(μ : Measure (ℕ × A)) = (μ : Measure (ℕ × A)) ({j} ×ˢ Set.univ)) :=
            fun j => by
              rw [lintegral_congr (fun p => hf j p), lintegral_congr (fun p => hg j p),
                lintegral_indicator_one ((measurableSet_singleton j).prod MeasurableSet.univ)]
          exact ⟨fun h j => (e j).2 (h.2 j), fun h => ⟨inferInstance, fun j => (e j).1 (h j)⟩⟩
        rw [hset]
        exact isClosed_iInter fun j => isClosed_eq
          (ProbabilityMeasure.continuous_lintegral_boundedContinuousFunction (f j))
          (ProbabilityMeasure.continuous_lintegral_boundedContinuousFunction (g j))
      have G2 : IsClosed {μ : ProbabilityMeasure (ℕ × A) | (μ : Measure (ℕ × A)) ∈ occD M} := by
        clear F_path F_one F_stable hirr
        have hset : {μ : ProbabilityMeasure (ℕ × A) | (μ : Measure (ℕ × A)) ∈ occD M} =
            {μ : ProbabilityMeasure (ℕ × A) | (μ : Measure (ℕ × A)) ∈ occR M} ∩
            {μ : ProbabilityMeasure (ℕ × A) | ∀ i, ∃ a, (μ : Measure (ℕ × A)) ({i} ×ˢ {a}ᶜ) = 0} := by
          ext μ
          rw [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_ofPred_eq, Set.mem_ofPred_eq, F_charD,
            F_charR]
        rw [hset]
        refine G1.inter (IsSeqClosed.isClosed ?_)
        intro μs μ hμs hlim i
        choose a ha using fun n => hμs n i
        obtain ⟨b, -, ψ, hψ, hab⟩ := isCompact_univ.tendsto_subseq (x := a) (fun n => Set.mem_univ _)
        refine ⟨b, ?_⟩
        have hlim' : Tendsto (fun n => μs (ψ n)) atTop (𝓝 μ) := hlim.comp hψ.tendsto_atTop
        have hSm : MeasurableSet ({i} ×ˢ Set.univ : Set (ℕ × A)) :=
          (measurableSet_singleton i).prod MeasurableSet.univ
        have hS : Tendsto (fun n => (μs (ψ n) : Measure (ℕ × A)) ({i} ×ˢ Set.univ)) atTop
            (𝓝 ((μ : Measure (ℕ × A)) ({i} ×ˢ Set.univ))) := by
          refine ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hlim' ?_
          rw [((isClopen_discrete {i}).prod isClopen_univ).frontier_eq, measure_empty]
        have hr : ∀ r : ℝ, 0 < r →
            (μ : Measure (ℕ × A)) (({i} ×ˢ Set.univ) \ ({i} ×ˢ Metric.closedBall b r)) = 0 := by
          intro r hr0
          have hF : IsClosed ({i} ×ˢ Metric.closedBall b r : Set (ℕ × A)) :=
            isClosed_singleton.prod Metric.isClosed_closedBall
          have hev : ∀ᶠ n in atTop, (μs (ψ n) : Measure (ℕ × A)) ({i} ×ˢ Set.univ) ≤
              (μs (ψ n) : Measure (ℕ × A)) ({i} ×ˢ Metric.closedBall b r) := by
            filter_upwards [hab (Metric.closedBall_mem_nhds b hr0)] with n hn
            calc (μs (ψ n) : Measure (ℕ × A)) ({i} ×ˢ Set.univ)
                ≤ (μs (ψ n) : Measure (ℕ × A)) ({i} ×ˢ Metric.closedBall b r ∪ {i} ×ˢ {a (ψ n)}ᶜ) := by
                  refine measure_mono fun p hp => ?_
                  by_cases hpa : p.2 = a (ψ n)
                  · left; exact ⟨hp.1, by rw [hpa]; exact hn⟩
                  · right; exact ⟨hp.1, hpa⟩
              _ ≤ (μs (ψ n) : Measure (ℕ × A)) ({i} ×ˢ Metric.closedBall b r) +
                  (μs (ψ n) : Measure (ℕ × A)) ({i} ×ˢ {a (ψ n)}ᶜ) := measure_union_le _ _
              _ = _ := by rw [ha (ψ n), add_zero]
          have hle : (μ : Measure (ℕ × A)) ({i} ×ˢ Set.univ) ≤
              (μ : Measure (ℕ × A)) ({i} ×ˢ Metric.closedBall b r) := by
            rw [← hS.limsup_eq]
            exact (Filter.limsup_le_limsup hev).trans
              (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim' hF)
          rw [measure_sdiff (Set.prod_mono le_rfl (Set.subset_univ _)) hF.measurableSet.nullMeasurableSet
            (measure_ne_top _ _)]
          exact tsub_eq_zero_of_le hle
        refine measure_mono_null (t := ⋃ m : ℕ, ({i} ×ˢ Set.univ) \
          ({i} ×ˢ Metric.closedBall b (1 / ((m : ℝ) + 1)))) ?_
          (measure_iUnion_null fun m => hr _ Nat.one_div_pos_of_nat)
        rintro ⟨p1, p2⟩ ⟨hp1, hp2⟩
        have hd : 0 < dist p2 b := dist_pos.mpr hp2
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt hd
        refine Set.mem_iUnion.mpr ⟨m, ⟨hp1, trivial⟩, fun h => ?_⟩
        have := Metric.mem_closedBall.mp h.2
        linarith
      have G3 : Convex ℝ≥0∞ (occR M) := by
        clear F_path F_one F_stable hirr
        intro x hx y hy a b _ _ hab
        rw [F_charR] at hx hy ⊢
        obtain ⟨hx1, hx2⟩ := hx
        obtain ⟨hy1, hy2⟩ := hy
        refine ⟨⟨?_⟩, fun j => ?_⟩
        · rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, measure_univ, measure_univ,
            smul_eq_mul, smul_eq_mul, mul_one, mul_one, hab]
        · rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, hx2 j, hy2 j,
            Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
      have G4 : Set.extremePoints ℝ≥0∞ (occR M) ⊆ occD M := by
        clear F_path F_one hirr
        intro μ hμext
        have hμR : μ ∈ occR M := hμext.1
        obtain ⟨hprob, hinv⟩ := (F_charR μ).1 hμR
        refine (F_charD μ).2 ⟨⟨hprob, hinv⟩, ?_⟩
        obtain ⟨φ, -, η, hη, hμeq⟩ := hμR
        have hφP : ∀ k, IsProbabilityMeasure (φ.rule k) := φ.isProb
        have hsl : ∀ (i : ℕ) (B : Set (ℕ × A)), MeasurableSet B →
            μ (B ∩ {i} ×ˢ Set.univ) = ENNReal.ofReal (η i) * φ.rule i (Prod.mk i ⁻¹' B) := by
          intro i B hB
          have hB' : MeasurableSet (B ∩ {i} ×ˢ Set.univ) :=
            hB.inter ((measurableSet_singleton i).prod MeasurableSet.univ)
          rw [hμeq, occ, Measure.sum_apply _ hB', tsum_eq_single i]
          · rw [Measure.smul_apply, Measure.dirac_prod, Measure.map_apply measurable_prodMk_left hB',
              smul_eq_mul]
            congr 2
            ext a; simp
          · intro k hk
            rw [Measure.smul_apply, Measure.dirac_prod, Measure.map_apply measurable_prodMk_left hB']
            have : Prod.mk k ⁻¹' (B ∩ {i} ×ˢ Set.univ) = (∅ : Set A) := by ext a; simp [hk]
            rw [this, measure_empty, smul_zero]
        have hslice : ∀ i, μ ({i} ×ˢ Set.univ) = ENNReal.ofReal (η i) := by
          intro i
          have := hsl i Set.univ MeasurableSet.univ
          rw [Set.univ_inter, Set.preimage_univ, measure_univ, mul_one] at this
          exact this
        have hstr : ∀ i, μ.restrict ({i} ×ˢ Set.univ) =
            μ ({i} ×ˢ Set.univ) • (Measure.dirac i).prod (φ.rule i) := by
          intro i
          ext B hB
          rw [Measure.restrict_apply hB, hsl i B hB, Measure.smul_apply, Measure.dirac_prod,
            Measure.map_apply measurable_prodMk_left hB, hslice i, smul_eq_mul]
        obtain ⟨-, hpos, hkac⟩ := F_stable φ μ hprob hinv hstr
        intro i
        by_contra hcon
        push Not at hcon
        have hc0 : μ ({i} ×ˢ Set.univ) ≠ 0 := (hpos i).ne'
        have hcT : μ ({i} ×ˢ Set.univ) ≠ ⊤ := measure_ne_top _ _
        -- the action law at i is not a Dirac mass
        have hnd : ∀ a : A, φ.rule i {a}ᶜ ≠ 0 := by
          intro a ha
          apply hcon a
          have h1 := hsl i ({i} ×ˢ {a}ᶜ) ((measurableSet_singleton i).prod (measurableSet_singleton a).compl)
          have h2 : ({i} ×ˢ {a}ᶜ : Set (ℕ × A)) ∩ {i} ×ˢ Set.univ = {i} ×ˢ {a}ᶜ :=
            Set.inter_eq_left.2 (Set.prod_mono subset_rfl (Set.subset_univ _))
          have h3 : Prod.mk i ⁻¹' ({i} ×ˢ {a}ᶜ : Set (ℕ × A)) = {a}ᶜ := by ext b; simp
          rw [h2, h3, ha, mul_zero] at h1
          exact h1
        obtain ⟨B, hBm, hB1, hB2⟩ : ∃ B : Set A, MeasurableSet B ∧ φ.rule i B ≠ 0 ∧ φ.rule i Bᶜ ≠ 0 := by
          by_contra hno
          push Not at hno
          have hball : ∀ n : ℕ, ∃ x : A, φ.rule i (Metric.ball x (1 / ((n : ℝ) + 1)))ᶜ = 0 := by
            intro n
            obtain ⟨t, -, htf, hcov⟩ := finite_cover_balls_of_compact (isCompact_univ (X := A))
              (Nat.one_div_pos_of_nat (n := n))
            by_contra hx
            push Not at hx
            have h0 : ∀ x ∈ t, φ.rule i (Metric.ball x (1 / ((n : ℝ) + 1))) = 0 := by
              intro x _
              have := hno (Metric.ball x (1 / ((n : ℝ) + 1))) Metric.isOpen_ball.measurableSet
              rcases eq_or_ne (φ.rule i (Metric.ball x (1 / ((n : ℝ) + 1)))) 0 with h | h
              · exact h
              · exact absurd (this h) (hx x)
            have : φ.rule i Set.univ = 0 :=
              measure_mono_null hcov ((measure_biUnion_null_iff htf.countable).2 h0)
            simp at this
          choose x hx using hball
          set S := ⋂ n, Metric.ball (x n) (1 / ((n : ℝ) + 1)) with hS
          have hSc : φ.rule i Sᶜ = 0 := by
            rw [hS, Set.compl_iInter]; exact measure_iUnion_null hx
          obtain ⟨a, ha⟩ : S.Nonempty := by
            by_contra hne
            rw [Set.not_nonempty_iff_eq_empty] at hne
            rw [hne, Set.compl_empty, measure_univ] at hSc
            exact one_ne_zero hSc
          apply hnd a
          refine measure_mono_null (fun b hb => ?_) hSc
          intro hbS
          apply hb
          simp only [Set.mem_singleton_iff]
          apply dist_le_zero.1
          refine le_of_forall_pos_le_add fun ε hε => ?_
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
          have h1 : dist b (x n) < 1 / ((n : ℝ) + 1) := Set.mem_iInter.1 hbS n
          have h2 : dist a (x n) < 1 / ((n : ℝ) + 1) := Set.mem_iInter.1 ha n
          have := dist_triangle_right b a (x n)
          linarith
        have hsm : ∀ j : ℕ, MeasurableSet ({j} ×ˢ Set.univ : Set (ℕ × A)) :=
          fun j => (measurableSet_singleton j).prod MeasurableSet.univ
        obtain ⟨W, hW⟩ : ∃ W : Kernel (ℕ × A) (ℕ × A),
            W = Kernel.restrict (M.P ⊗ₖ (φ.kernel.comap Prod.snd measurable_snd)) (hTm {i}) := ⟨_, rfl⟩
        have hKs : ∀ (p : ℕ × A) (j : ℕ),
            (M.P ⊗ₖ (φ.kernel.comap Prod.snd measurable_snd)) p ({j} ×ˢ Set.univ) = M.P p {j} := by
          intro p j
          rw [Kernel.compProd_apply_prod (measurableSet_singleton j) MeasurableSet.univ]
          simp only [measure_univ, lintegral_const, one_mul, Measure.restrict_apply_univ]
        have hW1 : ∀ (ν : Measure (ℕ × A)) (j : ℕ), (W ∘ₘ ν) ({j} ×ˢ Set.univ) =
            if j = i then 0 else ∫⁻ p, M.P p {j} ∂ν := by
          intro ν j
          rw [Measure.bind_apply (hsm j) W.aemeasurable]
          split_ifs with hj
          · have : ({j} ×ˢ Set.univ : Set (ℕ × A)) ∩ Prod.fst ⁻¹' {i}ᶜ = ∅ := by
              ext p; simp [hj]
            simp_rw [hW, Kernel.restrict_apply' _ _ _ (hsm j), this, measure_empty, lintegral_zero]
          · have : ({j} ×ˢ Set.univ : Set (ℕ × A)) ∩ Prod.fst ⁻¹' {i}ᶜ = {j} ×ˢ Set.univ := by
              ext p; simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ,
                and_true, Set.mem_preimage, Set.mem_compl_iff, and_iff_left_iff_imp]
              intro h; rw [h]; exact hj
            simp_rw [hW, Kernel.restrict_apply' _ _ _ (hsm j), this, hKs]
        have hW2 : ∀ (ν : Measure (ℕ × A)) (S : Set A), (W ∘ₘ ν) ({i} ×ˢ S) = 0 := fun ν S =>
          measure_mono_null (Set.prod_mono subset_rfl (Set.subset_univ S)) (by rw [hW1, if_pos rfl])
        obtain ⟨ρ2, hρ2⟩ : ∃ ρ : Measure A, ρ = (φ.rule i).restrict Bᶜ := ⟨_, rfl⟩
        have hρ2f : IsFiniteMeasure ρ2 := by rw [hρ2]; infer_instance
        obtain ⟨ν2, hν2⟩ : ∃ f : ℕ → Measure (ℕ × A), f = fun n =>
          (fun ν : Measure (ℕ × A) => W ∘ₘ ν)^[n] ((Measure.dirac i).prod ρ2) := ⟨_, rfl⟩
        obtain ⟨νf, hνf⟩ : ∃ f : ℕ → Measure (ℕ × A), f = fun n =>
          (fun ν : Measure (ℕ × A) => W ∘ₘ ν)^[n] ((Measure.dirac i).prod (φ.rule i)) := ⟨_, rfl⟩
        have hkac' : μ ({i} ×ˢ Set.univ) • Measure.sum νf ≤ μ := by
          rw [hνf, hW]; exact hkac i
        obtain ⟨c, hc⟩ : ∃ c, c = μ ({i} ×ˢ Set.univ) := ⟨_, rfl⟩
        rw [← hc] at hkac' hc0 hcT
        have hsucc : ∀ n, ν2 (n + 1) = W ∘ₘ ν2 n := fun n => by
          rw [hν2]; exact Function.iterate_succ_apply' _ n _
        have hsuccf : ∀ n, νf (n + 1) = W ∘ₘ νf n := fun n => by
          rw [hνf]; exact Function.iterate_succ_apply' _ n _
        have hz2 : ν2 0 = (Measure.dirac i).prod ρ2 := by rw [hν2]; rfl
        have hzf : νf 0 = (Measure.dirac i).prod (φ.rule i) := by rw [hνf]; rfl
        have hmono : ∀ n, ν2 n ≤ νf n := by
          intro n
          induction n with
          | zero =>
            rw [hz2, hzf, Measure.dirac_prod, Measure.dirac_prod, hρ2]
            exact Measure.map_mono Measure.restrict_le_self measurable_prodMk_left
          | succ n ih =>
            rw [hsucc, hsuccf]
            refine Measure.le_iff.2 fun s hs => ?_
            rw [Measure.bind_apply hs W.aemeasurable, Measure.bind_apply hs W.aemeasurable]
            exact lintegral_mono' ih le_rfl
        have hm2le : Measure.sum ν2 ≤ Measure.sum νf := Measure.le_iff.2 fun s hs => by
          rw [Measure.sum_apply _ hs, Measure.sum_apply _ hs]
          exact ENNReal.tsum_le_tsum fun n => hmono n s
        have hmfin : Measure.sum νf Set.univ ≠ ⊤ := by
          intro htop
          have h1 := hkac' Set.univ
          rw [Measure.smul_apply, smul_eq_mul, htop, ENNReal.mul_top hc0, measure_univ] at h1
          exact absurd h1 (by simp)
        have hm2fin : Measure.sum ν2 Set.univ ≠ ⊤ := ne_top_of_le_ne_top hmfin (hm2le Set.univ)
        have h0s : ∀ S : Set (ℕ × A), MeasurableSet S → ν2 0 S = ρ2 (Prod.mk i ⁻¹' S) := by
          intro S hS
          rw [hz2, Measure.dirac_prod, Measure.map_apply measurable_prodMk_left hS]
        have hm2s : ∀ j, j ≠ i → Measure.sum ν2 ({j} ×ˢ Set.univ) = ∫⁻ p, M.P p {j} ∂(Measure.sum ν2) := by
          intro j hj
          rw [Measure.sum_apply _ (hsm j), lintegral_sum_measure, tsum_eq_zero_add' ENNReal.summable,
            h0s _ (hsm j)]
          have : Prod.mk i ⁻¹' ({j} ×ˢ Set.univ : Set (ℕ × A)) = ∅ := by
            ext a; simp [Ne.symm hj]
          rw [this, measure_empty, zero_add]
          congr 1; ext n
          rw [hsucc, hW1, if_neg hj]
        have hm2i : Measure.sum ν2 ({i} ×ˢ Set.univ) = φ.rule i Bᶜ := by
          rw [Measure.sum_apply _ (hsm i), tsum_eq_zero_add' ENNReal.summable, h0s _ (hsm i)]
          have : Prod.mk i ⁻¹' ({i} ×ˢ Set.univ : Set (ℕ × A)) = Set.univ := by ext a; simp
          rw [this, hρ2, Measure.restrict_apply_univ]
          have : ∀ n, ν2 (n + 1) ({i} ×ˢ Set.univ) = 0 := fun n => by rw [hsucc]; exact hW2 _ _
          simp only [this, tsum_zero, add_zero]
        have hm2iB : Measure.sum ν2 ({i} ×ˢ B) = 0 := by
          have hmB : MeasurableSet ({i} ×ˢ B : Set (ℕ × A)) := (measurableSet_singleton i).prod hBm
          rw [Measure.sum_apply _ hmB, tsum_eq_zero_add' ENNReal.summable, h0s _ hmB]
          have : Prod.mk i ⁻¹' ({i} ×ˢ B : Set (ℕ × A)) = B := by ext a; simp
          rw [this, hρ2, Measure.restrict_apply hBm, Set.inter_compl_self, measure_empty, zero_add]
          have : ∀ n, ν2 (n + 1) ({i} ×ˢ B) = 0 := fun n => by rw [hsucc]; exact hW2 _ _
          simp only [this, tsum_zero]
        have hunivS : (⋃ j : ℕ, ({j} ×ˢ Set.univ : Set (ℕ × A))) = Set.univ := by
          ext p; simp
        have hdisjS : Pairwise (Function.onFun Disjoint fun j : ℕ => ({j} ×ˢ Set.univ : Set (ℕ × A))) :=
          fun a b h => Set.disjoint_prod.2 (Or.inl (Set.disjoint_singleton.2 h))
        have hinv2 : ∀ j, ∫⁻ p, M.P p {j} ∂(Measure.sum ν2) = Measure.sum ν2 ({j} ×ˢ Set.univ) := by
          intro j
          rcases eq_or_ne j i with hj | hj
          · rw [hj]
            have hF : ∑' j, ∫⁻ p, M.P p {j} ∂(Measure.sum ν2) = Measure.sum ν2 Set.univ := by
              rw [← lintegral_tsum fun j => (M.P.measurable_coe (measurableSet_singleton j)).aemeasurable]
              have : ∀ p : ℕ × A, ∑' j, M.P p {j} = 1 := by
                intro p
                rw [← measure_iUnion (fun a b h => Set.disjoint_singleton.2 h)
                  (fun j => measurableSet_singleton j), Set.iUnion_of_singleton, measure_univ]
              simp_rw [this, lintegral_one]
            have hG : ∑' j, Measure.sum ν2 ({j} ×ˢ Set.univ) = Measure.sum ν2 Set.univ := by
              rw [← measure_iUnion hdisjS hsm, hunivS]
            have hsplit : ∀ f : ℕ → ℝ≥0∞, ∑' j, f j = f i + ∑' j, if j = i then 0 else f j :=
              fun f => by convert ENNReal.tsum_eq_add_tsum_ite (f := f) i
            rw [hsplit] at hF hG
            have hite : (∑' j, if j = i then 0 else ∫⁻ p, M.P p {j} ∂(Measure.sum ν2)) =
                ∑' j, if j = i then 0 else Measure.sum ν2 ({j} ×ˢ Set.univ) := by
              congr 1; ext j; split_ifs with h
              · rfl
              · exact (hm2s j h).symm
            rw [hite] at hF
            have hfin : (∑' j, if j = i then 0 else Measure.sum ν2 ({j} ×ˢ Set.univ)) ≠ ⊤ :=
              ne_top_of_le_ne_top hm2fin (hG ▸ le_add_self)
            exact (ENNReal.add_left_inj hfin).1 (hF.trans hG.symm)
          · exact (hm2s j hj).symm
        -- the second half of the split cycle measure
        obtain ⟨y', hy'⟩ : ∃ y : Measure (ℕ × A), y = c • Measure.sum ν2 := ⟨_, rfl⟩
        have hy'le : y' ≤ μ := by
          intro s
          have h1 := hkac' s
          rw [Measure.smul_apply, smul_eq_mul] at h1
          rw [hy', Measure.smul_apply, smul_eq_mul]
          exact (mul_le_mul_right (hm2le s) c).trans h1
        have hy'fin : IsFiniteMeasure y' := ⟨by
          rw [hy', Measure.smul_apply, smul_eq_mul]
          exact ENNReal.mul_lt_top hcT.lt_top hm2fin.lt_top⟩
        have hy'inv : ∀ j, ∫⁻ p, M.P p {j} ∂y' = y' ({j} ×ˢ Set.univ) := by
          intro j
          rw [hy', lintegral_smul_measure, hinv2 j, Measure.smul_apply, smul_eq_mul]
        have hy'B : y' ({i} ×ˢ B) = 0 := by
          rw [hy', Measure.smul_apply, hm2iB, smul_zero]
        obtain ⟨D, hD'⟩ : ∃ D : Measure (ℕ × A), D = μ - y' := ⟨_, rfl⟩
        have hD : D + y' = μ := by rw [hD']; exact Measure.sub_add_cancel_of_le hy'le
        have hDs : ∀ s, D s + y' s = μ s := fun s => by rw [← hD, Measure.add_apply]
        have hDinv : ∀ j, ∫⁻ p, M.P p {j} ∂D = D ({j} ×ˢ Set.univ) := by
          intro j
          have h1 := hinv j
          rw [← hD, lintegral_add_measure, hy'inv j, Measure.add_apply] at h1
          exact (ENNReal.add_left_inj (measure_ne_top y' _)).1 h1
        have hβ0 : y' Set.univ ≠ 0 := by
          intro h0
          have h1 : y' ({i} ×ˢ Set.univ) = 0 := measure_mono_null (Set.subset_univ _) h0
          rw [hy', Measure.smul_apply, hm2i, smul_eq_mul] at h1
          rcases mul_eq_zero.1 h1 with h | h
          · exact hc0 h
          · exact hB2 h
        have hδ0 : D Set.univ ≠ 0 := by
          intro h0
          have h1 : D ({i} ×ˢ B) = 0 := measure_mono_null (Set.subset_univ _) h0
          have h2 := hDs ({i} ×ˢ B)
          rw [h1, hy'B, zero_add] at h2
          have h3 := hsl i ({i} ×ˢ B) ((measurableSet_singleton i).prod hBm)
          rw [Set.inter_eq_left.2 (Set.prod_mono subset_rfl (Set.subset_univ _)), ← h2,
            ← hslice i, ← hc] at h3
          have h4 : Prod.mk i ⁻¹' ({i} ×ˢ B : Set (ℕ × A)) = B := by ext a; simp
          rw [h4] at h3
          exact mul_ne_zero hc0 hB1 h3.symm
        have hδβ : D Set.univ + y' Set.univ = 1 := by rw [hDs, measure_univ]
        have hβT : y' Set.univ ≠ ⊤ := measure_ne_top _ _
        have hδT : D Set.univ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hδβ ▸ le_self_add)
        have hx : (D Set.univ)⁻¹ • D ∈ occR M := by
          refine (F_charR _).2 ⟨⟨?_⟩, fun j => ?_⟩
          · rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hδ0 hδT]
          · rw [lintegral_smul_measure, hDinv j, Measure.smul_apply, smul_eq_mul]
        have hy : (y' Set.univ)⁻¹ • y' ∈ occR M := by
          refine (F_charR _).2 ⟨⟨?_⟩, fun j => ?_⟩
          · rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hβ0 hβT]
          · rw [lintegral_smul_measure, hy'inv j, Measure.smul_apply, smul_eq_mul]
        have hseg : μ ∈ openSegment ℝ≥0∞ ((y' Set.univ)⁻¹ • y') ((D Set.univ)⁻¹ • D) := by
          refine ⟨y' Set.univ, D Set.univ, pos_iff_ne_zero.2 hβ0, pos_iff_ne_zero.2 hδ0,
            by rw [add_comm]; exact hδβ, ?_⟩
          rw [smul_smul, smul_smul, ENNReal.mul_inv_cancel hβ0 hβT, ENNReal.mul_inv_cancel hδ0 hδT,
            one_smul, one_smul, add_comm, hD]
        have heq := hμext.2 hy hx hseg
        have h1 : ((y' Set.univ)⁻¹ • y') ({i} ×ˢ B) = 0 := by
          rw [Measure.smul_apply, hy'B, smul_zero]
        rw [heq] at h1
        have h3 := hsl i ({i} ×ˢ B) ((measurableSet_singleton i).prod hBm)
        rw [Set.inter_eq_left.2 (Set.prod_mono subset_rfl (Set.subset_univ _)), h1,
          ← hslice i, ← hc] at h3
        have h4 : Prod.mk i ⁻¹' ({i} ×ˢ B : Set (ℕ × A)) = B := by ext a; simp
        rw [h4] at h3
        exact mul_ne_zero hc0 hB1 h3.symm
      exact ⟨G1, G2, G3, G4⟩
