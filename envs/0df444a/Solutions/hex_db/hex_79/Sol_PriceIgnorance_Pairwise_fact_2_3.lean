-- Prove2me | solution 1 for PriceIgnorance.Pairwise.fact_2_3
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T16:33:44.858527+00:00
-- url     : https://prove2.me/submissions/b1d16f58-0ffd-4df2-a5b9-8ee805cd92ca

import Mathlib
import Definitions.hex_1e.hex_68.Def_LaconicBarrier_KWiseIndep

open MeasureTheory ProbabilityTheory

lemma kwise_prod {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {v : ℕ} {Z : Fin v → Ω → ℝ}
    {k : ℕ} (hZ : LaconicBarrier.KWiseIndep μ Z k) (T : Finset (Fin v)) (hT : T.card ≤ k)
    (sets : Fin v → Set ℝ) (hs : ∀ i ∈ T, MeasurableSet (sets i)) :
    μ (⋂ i ∈ T, Z i ⁻¹' sets i) = ∏ i ∈ T, μ (Z i ⁻¹' sets i) := by
  have h := (iIndepFun_iff_measure_inter_preimage_eq_mul.1 (hZ T hT)) Finset.univ
    (sets := fun i : T => sets i) (fun i _ => hs i i.2)
  simp only [Finset.mem_univ, Set.iInter_true] at h
  rw [Finset.prod_coe_sort T (fun i => μ (Z i ⁻¹' sets i))] at h
  rw [← h]
  congr 1
  ext ω
  simp

lemma kwise_of_prod {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {v : ℕ} {Z : Fin v → Ω → ℝ}
    {k : ℕ}
    (h : ∀ T : Finset (Fin v), T.card ≤ k → ∀ sets : Fin v → Set ℝ,
      (∀ i ∈ T, MeasurableSet (sets i)) →
      μ (⋂ i ∈ T, Z i ⁻¹' sets i) = ∏ i ∈ T, μ (Z i ⁻¹' sets i)) :
    LaconicBarrier.KWiseIndep μ Z k := by
  intro S hS
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro T sets hsets
  classical
  let sets' : Fin v → Set ℝ := fun t => if ht : t ∈ S then sets ⟨t, ht⟩ else Set.univ
  have hc : (T.map (Function.Embedding.subtype _)).card ≤ k := by
    rw [Finset.card_map]
    exact (Finset.card_le_univ T).trans (by simpa using hS)
  have := h (T.map (Function.Embedding.subtype _)) hc sets' (by
    intro i hi
    simp only [Finset.mem_map, Function.Embedding.coe_subtype] at hi
    obtain ⟨j, hj, rfl⟩ := hi
    simp only [sets', dif_pos j.2]
    exact hsets j hj)
  rw [Finset.prod_map] at this
  simp only [Function.Embedding.coe_subtype, sets', dif_pos (Subtype.prop _)] at this
  rw [← this]
  congr 1
  ext ω
  simp only [Set.mem_iInter, Set.mem_preimage, Finset.mem_map, Function.Embedding.coe_subtype,
    forall_exists_index, and_imp]
  constructor
  · rintro H _ ⟨i, hi⟩ hiT rfl
    simpa [sets', hi] using H ⟨i, hi⟩ hiT
  · intro H i hiT
    simpa [sets', i.2] using H i i hiT rfl

theorem solution {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {a b : ℕ} (X : Fin a → Ω → ℝ) (Y : Fin b → Ω → ℝ) (k : ℕ)
    (hXm : ∀ i, Measurable (X i)) (hYm : ∀ j, Measurable (Y j))
    (hX : LaconicBarrier.KWiseIndep μ X k) (hY : LaconicBarrier.KWiseIndep μ Y k) :
    LaconicBarrier.KWiseIndep μ X (k - 1) ∧
    (∀ f : Fin a → ℝ → ℝ, (∀ i, Measurable (f i)) →
      LaconicBarrier.KWiseIndep μ (fun i ω => f i (X i ω)) k) ∧
    (IndepFun (fun ω i => X i ω) (fun ω j => Y j ω) μ →
      LaconicBarrier.KWiseIndep μ
        (fun t ω => Fin.append (fun i => X i ω) (fun j => Y j ω) t) k) := by
  refine ⟨fun S hS => hX S (hS.trans (Nat.sub_le k 1)), fun f hf S hS => ?_, fun hXY => ?_⟩
  · exact (hX S hS).comp (fun i => f i) (fun i => hf i)
  · classical
    apply kwise_of_prod
    intro T hT sets hsets
    let TX : Finset (Fin a) := T.preimage (Fin.castAdd b) (Fin.castAdd_injective a b).injOn
    let TY : Finset (Fin b) := T.preimage (Fin.natAdd a) (Fin.natAdd_injective b a).injOn
    have hTX : TX.card ≤ k := by
      refine le_trans ?_ hT
      exact Finset.card_le_card_of_injOn (Fin.castAdd b) (fun i hi => by simpa [TX] using hi)
        (Fin.castAdd_injective a b).injOn
    have hTY : TY.card ≤ k := by
      refine le_trans ?_ hT
      exact Finset.card_le_card_of_injOn (Fin.natAdd a) (fun i hi => by simpa [TY] using hi)
        (Fin.natAdd_injective b a).injOn
    set Z := fun t ω => Fin.append (fun i => X i ω) (fun j => Y j ω) t with hZ
    have hsplit : (⋂ t ∈ T, Z t ⁻¹' sets t) =
        (fun ω i => X i ω) ⁻¹' (⋂ i ∈ TX, (fun x => x i) ⁻¹' sets (Fin.castAdd b i)) ∩
        (fun ω j => Y j ω) ⁻¹' (⋂ j ∈ TY, (fun y => y j) ⁻¹' sets (Fin.natAdd a j)) := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_inter_iff, TX, TY,
        Finset.mem_preimage, hZ]
      constructor
      · intro H
        exact ⟨fun i hi => by simpa using H _ hi, fun j hj => by simpa using H _ hj⟩
      · rintro ⟨H1, H2⟩ t ht
        induction t using Fin.addCases with
        | left i => simpa using H1 i ht
        | right j => simpa using H2 j ht
    have hprod : ∏ t ∈ T, μ (Z t ⁻¹' sets t) =
        (∏ i ∈ TX, μ (X i ⁻¹' sets (Fin.castAdd b i))) *
        ∏ j ∈ TY, μ (Y j ⁻¹' sets (Fin.natAdd a j)) := by
      have e : ∀ {n : ℕ} (s : Finset (Fin n)) (g : Fin n → ENNReal),
          ∏ i ∈ s, g i = ∏ i, if i ∈ s then g i else 1 := by
        intro n s g; rw [Finset.prod_ite_mem]; simp
      rw [e T, e TX, e TY, Fin.prod_univ_add]
      simp [TX, TY, hZ]
    rw [hsplit, hXY.measure_inter_preimage_eq_mul _ _ ?_ ?_, hprod]
    · congr 1
      · rw [← kwise_prod hX TX hTX (fun i => sets (Fin.castAdd b i))
          (fun i hi => hsets _ (by simpa [TX] using hi))]
        congr 1; ext ω; simp
      · rw [← kwise_prod hY TY hTY (fun j => sets (Fin.natAdd a j))
          (fun j hj => hsets _ (by simpa [TY] using hj))]
        congr 1; ext ω; simp
    · exact Finset.measurableSet_biInter _ fun i hi =>
        measurable_pi_apply i (hsets _ (by simpa [TX] using hi))
    · exact Finset.measurableSet_biInter _ fun j hj =>
        measurable_pi_apply j (hsets _ (by simpa [TY] using hj))
