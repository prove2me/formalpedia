-- Prove2me | solution 1 for P07EffectiveEightRankFortyTwo
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-05T16:22:13.007525+00:00
-- url     : https://prove2.me/submissions/1deea239-7ed3-4ea1-afa1-1e01009460e0

import Definitions.hex_02.hex_16.Def_P07Effective8Rank42
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace P07FullWitness42

private theorem output_distinct : ∀ (j : Fin 256) (a b : Fin 5), a ≠ b →
    Nat.land j.val (terms a) = 0 → Nat.land j.val (terms b) = 0 →
    Nat.lor j.val (terms a) ≠ Nat.lor j.val (terms b) := by decide

theorem multiplication_coefficient (i j : Fin 256) :
    multiplicationMatrix i j =
      (if Nat.land j.val 57 = 0 ∧ Nat.lor j.val 57 = i.val then 1 else 0) +
      (if Nat.land j.val 92 = 0 ∧ Nat.lor j.val 92 = i.val then 1 else 0) +
      (if Nat.land j.val 99 = 0 ∧ Nat.lor j.val 99 = i.val then 1 else 0) +
      (if Nat.land j.val 150 = 0 ∧ Nat.lor j.val 150 = i.val then 1 else 0) +
      (if Nat.land j.val 202 = 0 ∧ Nat.lor j.val 202 = i.val then 1 else 0) := by
  let c0 := Nat.land j.val 57 = 0 ∧ Nat.lor j.val 57 = i.val
  let c1 := Nat.land j.val 92 = 0 ∧ Nat.lor j.val 92 = i.val
  let c2 := Nat.land j.val 99 = 0 ∧ Nat.lor j.val 99 = i.val
  let c3 := Nat.land j.val 150 = 0 ∧ Nat.lor j.val 150 = i.val
  let c4 := Nat.land j.val 202 = 0 ∧ Nat.lor j.val 202 = i.val
  have hout : i.val ∈ outputs j ↔ c0 ∨ c1 ∨ c2 ∨ c3 ∨ c4 := by
    simp [outputs, c0, c1, c2, c3, c4, and_comm]
    constructor
    · rintro ⟨a, heq, hland, hcases⟩
      rcases hcases with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl ⟨hland, heq⟩
      · exact Or.inr (Or.inl ⟨hland, heq⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨hland, heq⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hland, heq⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (⟨hland, heq⟩))))
    · rintro (⟨hland, heq⟩ | ⟨hland, heq⟩ | ⟨hland, heq⟩ | ⟨hland, heq⟩ | ⟨hland, heq⟩)
      · exact ⟨57, heq, hland, Or.inl rfl⟩
      · exact ⟨92, heq, hland, Or.inr (Or.inl rfl)⟩
      · exact ⟨99, heq, hland, Or.inr (Or.inr (Or.inl rfl))⟩
      · exact ⟨150, heq, hland, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
      · exact ⟨202, heq, hland, Or.inr (Or.inr (Or.inr (Or.inr (rfl))))⟩
  have h01 : ¬(c0 ∧ c1) := by
    rintro ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩
    exact output_distinct j 0 1 (by decide) ha hc (hb.trans hd.symm)
  have h02 : ¬(c0 ∧ c2) := by
    rintro ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩
    exact output_distinct j 0 2 (by decide) ha hc (hb.trans hd.symm)
  have h03 : ¬(c0 ∧ c3) := by
    rintro ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩
    exact output_distinct j 0 3 (by decide) ha hc (hb.trans hd.symm)
  have h04 : ¬(c0 ∧ c4) := by
    rintro ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩
    exact output_distinct j 0 4 (by decide) ha hc (hb.trans hd.symm)
  have h12 : ¬(c1 ∧ c2) := by
    rintro ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩
    exact output_distinct j 1 2 (by decide) ha hc (hb.trans hd.symm)
  have h13 : ¬(c1 ∧ c3) := by
    rintro ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩
    exact output_distinct j 1 3 (by decide) ha hc (hb.trans hd.symm)
  have h14 : ¬(c1 ∧ c4) := by
    rintro ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩
    exact output_distinct j 1 4 (by decide) ha hc (hb.trans hd.symm)
  have h23 : ¬(c2 ∧ c3) := by
    rintro ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩
    exact output_distinct j 2 3 (by decide) ha hc (hb.trans hd.symm)
  have h24 : ¬(c2 ∧ c4) := by
    rintro ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩
    exact output_distinct j 2 4 (by decide) ha hc (hb.trans hd.symm)
  have h34 : ¬(c3 ∧ c4) := by
    rintro ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩
    exact output_distinct j 3 4 (by decide) ha hc (hb.trans hd.symm)
  simp only [multiplicationMatrix, hout]
  change (if c0 ∨ c1 ∨ c2 ∨ c3 ∨ c4 then (1 : F2) else 0) =
      (if c0 then 1 else 0) + (if c1 then 1 else 0) + (if c2 then 1 else 0) + (if c3 then 1 else 0) + (if c4 then 1 else 0)
  by_cases h0 : c0
  · simp_all
  by_cases h1 : c1
  · simp_all
  by_cases h2 : c2
  · simp_all
  by_cases h3 : c3
  · simp_all
  by_cases h4 : c4
  · simp_all
  simp_all

theorem dual_mask_complements :
    (({53, 105, 156, 163, 198} : Finset Nat).image (fun n => Nat.xor 255 n)) = {57, 92, 99, 150, 202} := by decide

private theorem classify_columns (j : Fin 256) :
    match chooseRepresentative j with
    | none => outputs j = ∅
    | some k => outputs j = outputs (representatives k) := by
  have hc : ∀ j : Fin 256, classValid j = true := by decide
  cases h : chooseRepresentative j with
  | none => simpa [classValid, h] using hc j
  | some k => simpa [classValid, h] using hc j

/-- The indicated square-zero quartic has multiplication rank exactly 42.
    The matrix is specified in the squarefree monomial basis above. -/
theorem multiplication_rank_42 : multiplicationMatrix.rank = 42 := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let N := multiplicationMatrix.submatrix pivotRows representatives
  have htri : N.IsLowerTriangular := by decide
  have hdiag : ∀ i, N.diag i ≠ 0 := by decide
  have hdet : N.det ≠ 0 := by
    simpa [Matrix.det_of_isLowerTriangular N htri, Finset.prod_ne_zero_iff] using hdiag
  have hrank : N.rank = 42 := by
    simpa using Matrix.rank_of_det_ne_zero hdet
  have hlo : 42 ≤ multiplicationMatrix.rank := by
    have h := Matrix.rank_submatrix_le multiplicationMatrix pivotRows representatives
    change N.rank ≤ multiplicationMatrix.rank at h
    rwa [hrank] at h
  have hspan (j : Fin 256) :
      multiplicationMatrix.col j ∈ Submodule.span F2
        (Set.range (fun k : Fin 42 => multiplicationMatrix.col (representatives k))) := by
    cases hc : chooseRepresentative j with
    | none =>
        have hz := classify_columns j
        simp only [hc] at hz
        have hcol : multiplicationMatrix.col j = 0 := by
          funext i
          simp [Matrix.col, multiplicationMatrix, hz]
        rw [hcol]
        exact Submodule.zero_mem _
    | some k =>
        have he := classify_columns j
        simp only [hc] at he
        have hcol : multiplicationMatrix.col j = multiplicationMatrix.col (representatives k) := by
          funext i
          simp [Matrix.col, multiplicationMatrix, he]
        rw [hcol]
        exact Submodule.subset_span ⟨k, rfl⟩
  have hhi : multiplicationMatrix.rank ≤ 42 := by
    rw [Matrix.rank_eq_finrank_span_cols]
    calc
      _ ≤ Module.finrank F2 (Submodule.span F2
          (Set.range (fun k : Fin 42 => multiplicationMatrix.col (representatives k)))) := by
        refine Submodule.finrank_mono (Submodule.span_le.mpr ?_)
        rintro _ ⟨j, rfl⟩
        exact hspan j
      _ ≤ 42 := by
        simpa only [Set.finrank, Fintype.card_fin] using
          (finrank_range_le_card (R := F2)
            (fun k : Fin 42 => multiplicationMatrix.col (representatives k)))
  exact le_antisymm hhi hlo

end P07FullWitness42

namespace P07Witnesses42

theorem witness42_contraction_injective : Function.Injective witness42ContractionLinear := by
  intro x y h
  change (fun t => witness42Contraction x t) = (fun t => witness42Contraction y t) at h
  have h0 : x 0 = y 0 := by
    have hc := congrFun h ⟨162, by decide⟩
    have hb : Nat.testBit 162 0 = false := by decide
    simpa [witness42Contraction, witness42Terms, Fin.sum_univ_succ, hb] using hc
  have h1 : x 1 = y 1 := by
    have hc := congrFun h ⟨161, by decide⟩
    have hb : Nat.testBit 161 1 = false := by decide
    simpa [witness42Contraction, witness42Terms, Fin.sum_univ_succ, hb] using hc
  have h2 : x 2 = y 2 := by
    have hc := congrFun h ⟨49, by decide⟩
    have hb : Nat.testBit 49 2 = false := by decide
    simpa [witness42Contraction, witness42Terms, Fin.sum_univ_succ, hb] using hc
  have h3 : x 3 = y 3 := by
    have hc := congrFun h ⟨97, by decide⟩
    have hb : Nat.testBit 97 3 = false := by decide
    simpa [witness42Contraction, witness42Terms, Fin.sum_univ_succ, hb] using hc
  have h4 : x 4 = y 4 := by
    have hc := congrFun h ⟨37, by decide⟩
    have hb : Nat.testBit 37 4 = false := by decide
    simpa [witness42Contraction, witness42Terms, Fin.sum_univ_succ, hb] using hc
  have h5 : x 5 = y 5 := by
    have hc := congrFun h ⟨131, by decide⟩
    have hb : Nat.testBit 131 5 = false := by decide
    simpa [witness42Contraction, witness42Terms, Fin.sum_univ_succ, hb] using hc
  have h6 : x 6 = y 6 := by
    have hc := congrFun h ⟨41, by decide⟩
    have hb : Nat.testBit 41 6 = false := by decide
    simpa [witness42Contraction, witness42Terms, Fin.sum_univ_succ, hb] using hc
  have h7 : x 7 = y 7 := by
    have hc := congrFun h ⟨35, by decide⟩
    have hb : Nat.testBit 35 7 = false := by decide
    simpa [witness42Contraction, witness42Terms, Fin.sum_univ_succ, hb] using hc
  funext i
  fin_cases i <;> assumption

theorem witness42_contraction_rank :
    Module.finrank (ZMod 2) (LinearMap.range witness42ContractionLinear) = 8 := by
  rw [LinearMap.finrank_range_of_inj witness42_contraction_injective]
  exact Module.finrank_fin_fun (ZMod 2)
end P07Witnesses42

theorem solution :
  (∀ i j : Fin 256, P07FullWitness42.multiplicationMatrix i j =
      (if Nat.land j.val 57 = 0 ∧ Nat.lor j.val 57 = i.val then 1 else 0) +
      (if Nat.land j.val 92 = 0 ∧ Nat.lor j.val 92 = i.val then 1 else 0) +
      (if Nat.land j.val 99 = 0 ∧ Nat.lor j.val 99 = i.val then 1 else 0) +
      (if Nat.land j.val 150 = 0 ∧ Nat.lor j.val 150 = i.val then 1 else 0) +
      (if Nat.land j.val 202 = 0 ∧ Nat.lor j.val 202 = i.val then 1 else 0)) ∧
  P07FullWitness42.multiplicationMatrix.rank = 42 ∧
  Module.finrank (ZMod 2) (LinearMap.range P07Witnesses42.witness42ContractionLinear) = 8 := by
  exact ⟨P07FullWitness42.multiplication_coefficient,
    P07FullWitness42.multiplication_rank_42,
    P07Witnesses42.witness42_contraction_rank⟩

#print axioms solution
