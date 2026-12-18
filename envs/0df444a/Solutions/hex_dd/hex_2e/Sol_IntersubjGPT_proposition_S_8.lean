-- Prove2me | solution 1 for IntersubjGPT.proposition_S_8
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:39:14.577948+00:00
-- url     : https://prove2.me/submissions/0f90628d-987b-487d-aeca-f90c2a9cc5b3

import Mathlib
import Definitions.hex_b9.hex_97.Def_IntersubjGPT_Measurements
import Definitions.hex_78.hex_63.Def_IntersubjGPT_GPTSystem
import Definitions.hex_23.hex_57.Def_IntersubjGPT_EVM

open IntersubjGPT

section EVMlemmas

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {S : Set E}

/-- Finite sums of affine functions are affine. -/
private lemma s8_isAffineOn_sum {ι : Type*} (F : Finset ι) (f : ι → S → ℝ)
    (h : ∀ i ∈ F, IsAffineOn S (f i)) : IsAffineOn S (∑ i ∈ F, f i) := by
  intro s t r θ h0 h1 hr
  simp only [Finset.sum_apply]
  rw [Finset.sum_congr rfl (fun i hi => h i hi s t r θ h0 h1 hr), Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]

variable {X : Type*} [MeasurableSpace X]

private lemma s8_evm_empty {D : Set X → S → ℝ} (hD : IsEVM (effects S) 1 (gptEval S) D) : D ∅ = 0 := by
  funext s
  have h := hD.2.2.2 (fun _ => ∅) (fun _ => MeasurableSet.empty)
    (fun i j _ => by simp [Function.onFun]) s
  simp only [gptEval, Set.iUnion_empty] at h
  have hs : Summable (fun _ : ℕ => D ∅ s) := h.summable
  rw [summable_const_iff] at hs
  simpa using hs

private lemma s8_evm_union {D : Set X → S → ℝ} (hD : IsEVM (effects S) 1 (gptEval S) D) {P Q : Set X}
    (hP : MeasurableSet P) (hQ : MeasurableSet Q) (hPQ : Disjoint P Q) :
    D (P ∪ Q) = D P + D Q := by
  classical
  funext s
  let U : ℕ → Set X := fun n => if n = 0 then P else if n = 1 then Q else ∅
  have hU : ∀ n, MeasurableSet (U n) := by
    intro n; simp only [U]; split_ifs
    · exact hP
    · exact hQ
    · exact MeasurableSet.empty
  have hdisj : Pairwise (Function.onFun Disjoint U) := by
    intro i j hij
    simp only [Function.onFun, U]
    split_ifs with h1 h2 h3 h4 h5 h6 h7 <;> subst_vars <;>
      first | exact absurd rfl hij | exact hPQ | exact hPQ.symm | simp
  have hunion : (⋃ n, U n) = P ∪ Q := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_union, U]
    constructor
    · rintro ⟨n, hn⟩
      split_ifs at hn with h1 h2
      · exact Or.inl hn
      · exact Or.inr hn
      · exact absurd hn (Set.notMem_empty x)
    · rintro (h | h)
      · exact ⟨0, by simp [h]⟩
      · exact ⟨1, by simp [h]⟩
  have h1 := hD.2.2.2 U hU hdisj s
  rw [hunion] at h1
  have h2 : HasSum (fun n => gptEval S s (D (U n))) (∑ n ∈ ({0, 1} : Finset ℕ), gptEval S s (D (U n))) := by
    refine hasSum_sum_of_ne_finset_zero fun n hn => ?_
    have hn0 : n ≠ 0 := fun h => hn (by simp [h])
    have hn1 : n ≠ 1 := fun h => hn (by simp [h])
    simp only [gptEval, U, hn0, hn1, if_false, s8_evm_empty hD, Pi.zero_apply]
  have := h1.unique h2
  simp only [gptEval] at this
  rw [this, Finset.sum_pair (by norm_num)]
  simp [U]

end EVMlemmas

open Classical in
/-- The pushforward of an EVM along a measurable map is an EVM. -/
private lemma s8_push_evm {E : Type*} [AddCommGroup E] [Module ℝ E] (S : Set E)
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (B : Set X → S → ℝ)
    (hB : B ∈ EVMs (effects S) 1 (gptEval S) X) (f : X → Y) (hf : Measurable f) :
    (fun W : Set Y => if MeasurableSet W then B (f ⁻¹' W) else 0) ∈
      EVMs (effects S) 1 (gptEval S) Y := by
  classical
  obtain ⟨hB1, _, hB3, hB4⟩ := hB
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro W hW
    simp only [if_pos hW]
    exact hB1 _ (hf hW)
  · intro W hW
    simp only [if_neg hW]
  · simp only [MeasurableSet.univ, if_true, Set.preimage_univ]
    exact hB3
  · intro U hU hdisj s
    have hsum := hB4 (fun n => f ⁻¹' U n) (fun n => hf (hU n))
      (fun i j hij => Disjoint.preimage f (hdisj hij)) s
    have e1 : (fun n => gptEval S s (if MeasurableSet (U n) then B (f ⁻¹' U n) else 0)) =
        fun n => gptEval S s (B (f ⁻¹' U n)) := by
      funext n; rw [if_pos (hU n)]
    rw [e1]
    beta_reduce
    rw [if_pos (MeasurableSet.iUnion hU), Set.preimage_iUnion]
    exact hsum



/-- Monotonicity of an EVM on measurable sets. -/
private lemma s8_evm_mono {E : Type*} [AddCommGroup E] [Module ℝ E] {S : Set E}
    {X : Type*} [MeasurableSpace X] {D : Set X → S → ℝ}
    (hD : IsEVM (effects S) 1 (gptEval S) D) {P Q : Set X} (hP : MeasurableSet P)
    (hQ : MeasurableSet Q) (hPQ : P ⊆ Q) : D P ≤ D Q := by
  have e : Q = P ∪ (Q \ P) := (Set.union_diff_cancel hPQ).symm
  rw [e, s8_evm_union hD hP (hQ.diff hP) Set.disjoint_sdiff_right]
  exact le_add_of_nonneg_right (hD.1 _ (hQ.diff hP)).2.1


/-- Subadditivity of an EVM on measurable sets. -/
private lemma s8_evm_subadd {E : Type*} [AddCommGroup E] [Module ℝ E] {S : Set E}
    {X : Type*} [MeasurableSpace X] {D : Set X → S → ℝ}
    (hD : IsEVM (effects S) 1 (gptEval S) D) {P Q : Set X} (hP : MeasurableSet P)
    (hQ : MeasurableSet Q) : D (P ∪ Q) ≤ D P + D Q := by
  have e : P ∪ Q = P ∪ (Q \ P) := (Set.union_diff_self).symm
  rw [e, s8_evm_union hD hP (hQ.diff hP) Set.disjoint_sdiff_right]
  exact add_le_add le_rfl (s8_evm_mono hD (hQ.diff hP) hQ Set.diff_subset)

/-- A property of measurable subsets of `X × Y` that holds on measurable cylinders and is stable
under complements and countable unions holds for every measurable set. -/
private lemma s8_prod_induction {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Set (X × Y) → Prop)
    (hX : ∀ U, MeasurableSet U → P (U ×ˢ (Set.univ : Set Y)))
    (hY : ∀ V, MeasurableSet V → P ((Set.univ : Set X) ×ˢ V))
    (hempty : P ∅) (hcompl : ∀ W, MeasurableSet W → P W → P Wᶜ)
    (hunion : ∀ Ws : ℕ → Set (X × Y), (∀ n, MeasurableSet (Ws n)) → (∀ n, P (Ws n)) →
      P (⋃ n, Ws n)) :
    ∀ W, MeasurableSet W → P W := by
  have key : (‹MeasurableSpace X›.comap Prod.fst ⊔ ‹MeasurableSpace Y›.comap Prod.snd) ≤
      ({ MeasurableSet' := fun W => MeasurableSet W ∧ P W
         measurableSet_empty := ⟨MeasurableSet.empty, hempty⟩
         measurableSet_compl := fun W hW => ⟨hW.1.compl, hcompl W hW.1 hW.2⟩
         measurableSet_iUnion := fun Ws hWs =>
           ⟨MeasurableSet.iUnion fun n => (hWs n).1, hunion Ws (fun n => (hWs n).1)
             (fun n => (hWs n).2)⟩ } : MeasurableSpace (X × Y)) := by
    refine sup_le ?_ ?_
    · rw [MeasurableSpace.comap_le_iff_le_map]
      intro U hU
      have hpre : Prod.fst ⁻¹' U = U ×ˢ (Set.univ : Set Y) := by ext p; simp
      show MeasurableSet (Prod.fst ⁻¹' U) ∧ P (Prod.fst ⁻¹' U)
      rw [hpre]
      exact ⟨hU.prod MeasurableSet.univ, hX U hU⟩
    · rw [MeasurableSpace.comap_le_iff_le_map]
      intro V hV
      have hpre : Prod.snd ⁻¹' V = (Set.univ : Set X) ×ˢ V := by ext p; simp
      show MeasurableSet (Prod.snd ⁻¹' V) ∧ P (Prod.snd ⁻¹' V)
      rw [hpre]
      exact ⟨MeasurableSet.univ.prod hV, hY V hV⟩
  intro W hW
  exact (key W hW).2

theorem solution {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] (Sys : GPTSystem E)
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (A : Set X → Sys.S → ℝ)
    (B : Set Y → Sys.S → ℝ) (hA : A ∈ EVMs (effects Sys.S) 1 (gptEval Sys.S) X) (hB : B ∈ EVMs (effects Sys.S) 1 (gptEval Sys.S) Y)
    (hAI : IsIntersubjectiveEVM (effects Sys.S) 1 (gptEval Sys.S) A) (hBI : IsIntersubjectiveEVM (effects Sys.S) 1 (gptEval Sys.S) B) :
    ∀ C ∈ JMevm (effects Sys.S) 1 (gptEval Sys.S) A B, IsIntersubjectiveEVM (effects Sys.S) 1 (gptEval Sys.S) C := by
  classical
  intro C hC D hD W₁ W₂ hW₁ hW₂
  obtain ⟨hCevm, hC1, hC2⟩ := hC
  obtain ⟨hDevm, hD1, hD2⟩ := hD
  have hDnn : ∀ W, MeasurableSet W → 0 ≤ D W := fun W hW => (hDevm.1 W hW).2.1
  -- the good sets: no weight between `W` and its complement
  let G : Set (X × Y) → Prop := fun W => D (W ×ˢ Wᶜ) = 0 ∧ D (Wᶜ ×ˢ W) = 0
  -- marginal onto `X × X`
  let φ : (X × Y) × (X × Y) → X × X := fun p => (p.1.1, p.2.1)
  have hφ : Measurable φ := (measurable_fst.fst).prodMk (measurable_snd.fst)
  let Ed : Set (X × X) → Sys.S → ℝ := fun W => if MeasurableSet W then D (φ ⁻¹' W) else 0
  have hEd : Ed ∈ EVMs (effects Sys.S) 1 (gptEval Sys.S) (X × X) :=
    s8_push_evm Sys.S D hDevm φ hφ
  have hEdJM : Ed ∈ JMevm (effects Sys.S) 1 (gptEval Sys.S) A A := by
    refine ⟨hEd, fun U hU => ?_, fun U hU => ?_⟩
    · have hpre : φ ⁻¹' (U ×ˢ Set.univ) = (U ×ˢ (Set.univ : Set Y)) ×ˢ Set.univ := by
        ext p; simp [φ]
      simp only [Ed, if_pos (hU.prod MeasurableSet.univ), hpre]
      rw [hD1 _ (hU.prod MeasurableSet.univ), hC1 U hU]
    · have hpre : φ ⁻¹' (Set.univ ×ˢ U) = Set.univ ×ˢ (U ×ˢ (Set.univ : Set Y)) := by
        ext p; simp [φ]
      simp only [Ed, if_pos (MeasurableSet.univ.prod hU), hpre]
      rw [hD2 _ (hU.prod MeasurableSet.univ), hC1 U hU]
  -- marginal onto `Y × Y`
  let ψ : (X × Y) × (X × Y) → Y × Y := fun p => (p.1.2, p.2.2)
  have hψ : Measurable ψ := (measurable_fst.snd).prodMk (measurable_snd.snd)
  let Fd : Set (Y × Y) → Sys.S → ℝ := fun W => if MeasurableSet W then D (ψ ⁻¹' W) else 0
  have hFd : Fd ∈ EVMs (effects Sys.S) 1 (gptEval Sys.S) (Y × Y) :=
    s8_push_evm Sys.S D hDevm ψ hψ
  have hFdJM : Fd ∈ JMevm (effects Sys.S) 1 (gptEval Sys.S) B B := by
    refine ⟨hFd, fun V hV => ?_, fun V hV => ?_⟩
    · have hpre : ψ ⁻¹' (V ×ˢ Set.univ) = ((Set.univ : Set X) ×ˢ V) ×ˢ Set.univ := by
        ext p; simp [ψ]
      simp only [Fd, if_pos (hV.prod MeasurableSet.univ), hpre]
      rw [hD1 _ (MeasurableSet.univ.prod hV), hC2 V hV]
    · have hpre : ψ ⁻¹' (Set.univ ×ˢ V) = Set.univ ×ˢ ((Set.univ : Set X) ×ˢ V) := by
        ext p; simp [ψ]
      simp only [Fd, if_pos (MeasurableSet.univ.prod hV), hpre]
      rw [hD2 _ (MeasurableSet.univ.prod hV), hC2 V hV]
  have hAempty : A ∅ = 0 := s8_evm_empty hA
  have hBempty : B ∅ = 0 := s8_evm_empty hB
  -- cylinders are good
  have hcylX : ∀ U, MeasurableSet U → G (U ×ˢ (Set.univ : Set Y)) := by
    intro U hU
    have hc : (U ×ˢ (Set.univ : Set Y))ᶜ = Uᶜ ×ˢ (Set.univ : Set Y) := by
      ext p; simp
    rw [show G (U ×ˢ (Set.univ : Set Y)) = (D ((U ×ˢ (Set.univ : Set Y)) ×ˢ (U ×ˢ (Set.univ : Set Y))ᶜ) = 0 ∧
      D ((U ×ˢ (Set.univ : Set Y))ᶜ ×ˢ (U ×ˢ (Set.univ : Set Y))) = 0) from rfl, hc]
    constructor
    · have h := hAI Ed hEdJM U Uᶜ hU hU.compl
      have hpre : φ ⁻¹' (U ×ˢ Uᶜ) = (U ×ˢ (Set.univ : Set Y)) ×ˢ (Uᶜ ×ˢ (Set.univ : Set Y)) := by
        ext p; simp [φ]
      simp only [Ed, if_pos (hU.prod hU.compl), hpre, Set.inter_compl_self, hAempty] at h
      exact h
    · have h := hAI Ed hEdJM Uᶜ U hU.compl hU
      have hpre : φ ⁻¹' (Uᶜ ×ˢ U) = (Uᶜ ×ˢ (Set.univ : Set Y)) ×ˢ (U ×ˢ (Set.univ : Set Y)) := by
        ext p; simp [φ]
      simp only [Ed, if_pos (hU.compl.prod hU), hpre, Set.compl_inter_self, hAempty] at h
      exact h
  have hcylY : ∀ V, MeasurableSet V → G ((Set.univ : Set X) ×ˢ V) := by
    intro V hV
    have hc : ((Set.univ : Set X) ×ˢ V)ᶜ = (Set.univ : Set X) ×ˢ Vᶜ := by
      ext p; simp
    rw [show G ((Set.univ : Set X) ×ˢ V) = (D (((Set.univ : Set X) ×ˢ V) ×ˢ ((Set.univ : Set X) ×ˢ V)ᶜ) = 0 ∧
      D (((Set.univ : Set X) ×ˢ V)ᶜ ×ˢ ((Set.univ : Set X) ×ˢ V)) = 0) from rfl, hc]
    constructor
    · have h := hBI Fd hFdJM V Vᶜ hV hV.compl
      have hpre : ψ ⁻¹' (V ×ˢ Vᶜ) = ((Set.univ : Set X) ×ˢ V) ×ˢ ((Set.univ : Set X) ×ˢ Vᶜ) := by
        ext p; simp [ψ]
      simp only [Fd, if_pos (hV.prod hV.compl), hpre, Set.inter_compl_self, hBempty] at h
      exact h
    · have h := hBI Fd hFdJM Vᶜ V hV.compl hV
      have hpre : ψ ⁻¹' (Vᶜ ×ˢ V) = ((Set.univ : Set X) ×ˢ Vᶜ) ×ˢ ((Set.univ : Set X) ×ˢ V) := by
        ext p; simp [ψ]
      simp only [Fd, if_pos (hV.compl.prod hV), hpre, Set.compl_inter_self, hBempty] at h
      exact h
  -- the good sets are closed under complements and countable unions
  have hgood : ∀ W, MeasurableSet W → G W := by
    refine s8_prod_induction G hcylX hcylY ?_ ?_ ?_
    · refine ⟨?_, ?_⟩
      · simp only [Set.empty_prod]; exact s8_evm_empty hDevm
      · simp only [Set.prod_empty]; exact s8_evm_empty hDevm
    · rintro W _ ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · rw [compl_compl]; exact h2
      · rw [compl_compl]; exact h1
    · intro Ws hm hWs
      set W := ⋃ n, Ws n with hWdef
      have hWm : MeasurableSet W := MeasurableSet.iUnion hm
      refine ⟨?_, ?_⟩
      · funext s
        have hdisj : Pairwise (Function.onFun Disjoint fun n => disjointed Ws n ×ˢ Wᶜ) :=
          fun i j hij => Set.disjoint_prod.mpr (Or.inl (disjoint_disjointed Ws hij))
        have h := hDevm.2.2.2 (fun n => disjointed Ws n ×ˢ Wᶜ)
          (fun n => (MeasurableSet.disjointed hm n).prod hWm.compl) hdisj s
        rw [← Set.iUnion_prod_const, iUnion_disjointed] at h
        have hz : ∀ n, gptEval Sys.S s (D (disjointed Ws n ×ˢ Wᶜ)) = 0 := by
          intro n
          have hle := s8_evm_mono hDevm ((MeasurableSet.disjointed hm n).prod hWm.compl)
            ((hm n).prod (hm n).compl)
            (Set.prod_mono (disjointed_subset Ws n)
              (Set.compl_subset_compl.mpr (Set.subset_iUnion Ws n)))
          rw [(hWs n).1] at hle
          have hnn := hDnn _ ((MeasurableSet.disjointed hm n).prod hWm.compl)
          exact le_antisymm (hle s) (hnn s)
        simp only [hz] at h
        exact (hasSum_zero.unique h).symm
      · funext s
        have hdisj : Pairwise (Function.onFun Disjoint fun n => Wᶜ ×ˢ disjointed Ws n) :=
          fun i j hij => Set.disjoint_prod.mpr (Or.inr (disjoint_disjointed Ws hij))
        have h := hDevm.2.2.2 (fun n => Wᶜ ×ˢ disjointed Ws n)
          (fun n => hWm.compl.prod (MeasurableSet.disjointed hm n)) hdisj s
        rw [← Set.prod_iUnion, iUnion_disjointed] at h
        have hz : ∀ n, gptEval Sys.S s (D (Wᶜ ×ˢ disjointed Ws n)) = 0 := by
          intro n
          have hle := s8_evm_mono hDevm (hWm.compl.prod (MeasurableSet.disjointed hm n))
            ((hm n).compl.prod (hm n))
            (Set.prod_mono (Set.compl_subset_compl.mpr (Set.subset_iUnion Ws n))
              (disjointed_subset Ws n))
          rw [(hWs n).2] at hle
          have hnn := hDnn _ (hWm.compl.prod (MeasurableSet.disjointed hm n))
          exact le_antisymm (hle s) (hnn s)
        simp only [hz] at h
        exact (hasSum_zero.unique h).symm
  -- conclusion
  have e1 : W₁ ×ˢ W₂ = (W₁ ∩ W₂) ×ˢ W₂ ∪ (W₁ \ W₂) ×ˢ W₂ := by
    rw [← Set.union_prod, Set.inter_union_diff]
  have hd1 : Disjoint ((W₁ ∩ W₂) ×ˢ W₂) ((W₁ \ W₂) ×ˢ W₂) :=
    Set.disjoint_prod.mpr (Or.inl (Set.disjoint_sdiff_inter.symm))
  have hz1 : D ((W₁ \ W₂) ×ˢ W₂) = 0 := by
    have hle := s8_evm_mono hDevm ((hW₁.diff hW₂).prod hW₂) (hW₂.compl.prod hW₂)
      (Set.prod_mono (fun x hx => hx.2) le_rfl)
    rw [(hgood W₂ hW₂).2] at hle
    exact le_antisymm hle (hDnn _ ((hW₁.diff hW₂).prod hW₂))
  have hz2 : D ((W₁ ∩ W₂) ×ˢ W₂ᶜ) = 0 := by
    have hle := s8_evm_mono hDevm ((hW₁.inter hW₂).prod hW₂.compl) (hW₂.prod hW₂.compl)
      (Set.prod_mono Set.inter_subset_right le_rfl)
    rw [(hgood W₂ hW₂).1] at hle
    exact le_antisymm hle (hDnn _ ((hW₁.inter hW₂).prod hW₂.compl))
  rw [e1, s8_evm_union hDevm ((hW₁.inter hW₂).prod hW₂) ((hW₁.diff hW₂).prod hW₂) hd1, hz1,
    add_zero]
  have e2 : (W₁ ∩ W₂) ×ˢ (Set.univ : Set (X × Y)) = (W₁ ∩ W₂) ×ˢ W₂ ∪ (W₁ ∩ W₂) ×ˢ W₂ᶜ := by
    rw [← Set.prod_union, Set.union_compl_self]
  have hd2 : Disjoint ((W₁ ∩ W₂) ×ˢ W₂) ((W₁ ∩ W₂) ×ˢ W₂ᶜ) :=
    Set.disjoint_prod.mpr (Or.inr disjoint_compl_right)
  have h3 := hD1 (W₁ ∩ W₂) (hW₁.inter hW₂)
  rw [e2, s8_evm_union hDevm ((hW₁.inter hW₂).prod hW₂) ((hW₁.inter hW₂).prod hW₂.compl) hd2,
    hz2, add_zero] at h3
  exact h3
