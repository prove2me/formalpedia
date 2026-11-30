-- Prove2me | solution 1 for FamilyGenTest.eq_5_mendelian_prior
-- status  : ACCEPTED   (prove)
-- author  : @Anders Rodem
-- created : 2026-11-29T14:48:28.821278+00:00
-- url     : https://prove2.me/submissions/cd14078a-af40-46d0-bff0-24d7c5fb69dd

import Definitions.hex_9f.hex_98.Def_FamilyGenTest_Pedigree

open FamilyGenTest
namespace PriorNormalization

private noncomputable def factor {I : Type*} (P : Pedigree I) (p : I → Fin 3 → ℝ) (j : I) (g : I → Fin 3) : ℝ :=
  match P.parents j with
  | none => p j (g j)
  | some (f,m) => table1 (g f) (g m) (g j)

private theorem tableSum (a b : Fin 3) : ∑ x, table1 a b x = 1 := by
  have last (x y z : ℝ) : (![x,y,z] : Fin 3 → ℝ) 2 = z := rfl
  fin_cases a <;> fin_cases b <;> norm_num [Fin.sum_univ_three, table1, last]

private theorem tableNonneg (a b x : Fin 3) : 0 ≤ table1 a b x := by
  fin_cases a <;> fin_cases b <;> fin_cases x <;> norm_num [table1]

private theorem mass_one {I : Type*} [Fintype I] [DecidableEq I]
    (P : Pedigree I) (p : I → Fin 3 → ℝ)
    (hp : ∀ i, P.parents i = none → ∑ a, p i a = 1) (S : Finset I) :
    ∑ g : I → Fin 3, ∏ j, (if j ∈ S then factor P p j g else (3 : ℝ)⁻¹) = 1 := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hS : S.Nonempty
    · obtain ⟨i, hi, hmax⟩ := S.exists_max_image P.rank hS
      let e := Equiv.funSplitAt i (Fin 3)
      let K := Finset.univ.erase i
      let weight (T : Finset I) (g : I → Fin 3) := ∏ j, (if j ∈ T then factor P p j g else (3 : ℝ)⁻¹)
      have step : ∑ g, weight S g = ∑ g, weight (S.erase i) g := by
        rw [← e.symm.sum_comp (weight S), ← e.symm.sum_comp (weight (S.erase i))]
        rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
        apply Finset.sum_congr rfl
        intro b _
        let g (x : Fin 3) := e.symm (x,b)
        have own (x : Fin 3) : g x i = x := by simp [g, e, Equiv.funSplitAt, Equiv.piSplitAt]
        have elsewhere (j : I) (hj : j ≠ i) (x : Fin 3) : g x j = g 0 j := by
          simp [g, e, Equiv.funSplitAt, Equiv.piSplitAt, hj]
        have normi : ∑ x, factor P p i (g x) = 1 := by
          cases hc : P.parents i with
          | none => simpa [factor, hc, own] using hp i hc
          | some parents =>
            obtain ⟨f,m⟩ := parents
            obtain ⟨hf,hm⟩ := P.rank_lt _ _ _ hc
            have hfi : f ≠ i := fun h => (ne_of_lt hf) (congrArg P.rank h)
            have hmi : m ≠ i := fun h => (ne_of_lt hm) (congrArg P.rank h)
            simpa only [factor, hc, own, elsewhere f hfi, elsewhere m hmi] using
              (show ∑ x, table1 (g 0 f) (g 0 m) x = 1 from tableSum _ _)
        let u : I → ℝ := fun j => if j ∈ S then factor P p j (g 0) else (3 : ℝ)⁻¹
        have rest (j : I) (hj : j ≠ i) (x : Fin 3) :
            (if j ∈ S then factor P p j (g x) else (3 : ℝ)⁻¹) = u j := by
          by_cases hjs : j ∈ S
          · simp only [u, if_pos hjs]
            cases hc : P.parents j with
            | none => simp only [factor, hc, elsewhere j hj]
            | some parents =>
              obtain ⟨f,m⟩ := parents
              obtain ⟨hf,hm⟩ := P.rank_lt _ _ _ hc
              have hfi : f ≠ i := fun h => (ne_of_lt (lt_of_lt_of_le hf (hmax j hjs))) (congrArg P.rank h)
              have hmi : m ≠ i := fun h => (ne_of_lt (lt_of_lt_of_le hm (hmax j hjs))) (congrArg P.rank h)
              simp only [factor, hc, elsewhere f hfi, elsewhere m hmi, elsewhere j hj]
          · simp [u, hjs]
        have prodS (x : Fin 3) : weight S (g x) = (∏ j ∈ K, u j) * factor P p i (g x) := by
          unfold weight
          rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), if_pos hi]
          congr 1
          exact Finset.prod_congr rfl (fun j hj => rest j (Finset.mem_erase.mp hj).1 x)
        have prodE (x : Fin 3) : weight (S.erase i) (g x) = (∏ j ∈ K, u j) * (3 : ℝ)⁻¹ := by
          unfold weight
          rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), if_neg (Finset.notMem_erase _ _)]
          congr 1
          apply Finset.prod_congr rfl
          intro j hj
          have hji := (Finset.mem_erase.mp hj).1
          simpa [Finset.mem_erase, hji] using rest j hji x
        change ∑ x, weight S (g x) = ∑ x, weight (S.erase i) (g x)
        simp_rw [prodS, prodE]
        rw [← Finset.mul_sum, normi, mul_one, Fin.sum_univ_three]
        ring
      exact step.trans (ih _ (Finset.erase_ssubset hi))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
      simp

end PriorNormalization

open PriorNormalization in
theorem solution {I : Type*} [Fintype I] [DecidableEq I] (P : Pedigree I)
    (p : I → Fin 3 → ℝ) (hp0 : ∀ i, P.parents i = none → ∀ γ, 0 ≤ p i γ)
    (hp1 : ∀ i, P.parents i = none → ∑ γ, p i γ = 1) :
    (∀ g, 0 ≤ mendelian P p g) ∧ ∑ g, mendelian P p g = 1 := by
  classical
  constructor
  · intro g
    apply Finset.prod_nonneg
    intro i _
    cases hc : P.parents i with
    | none => exact hp0 i hc _
    | some parents => exact tableNonneg _ _ _
  · calc
      ∑ g, mendelian P p g =
          ∑ g : I → Fin 3, ∏ j, (if j ∈ (Finset.univ : Finset I) then factor P p j g else (3 : ℝ)⁻¹) := by
            apply Finset.sum_congr rfl
            intro g _
            unfold mendelian
            apply Finset.prod_congr rfl
            intro j _
            cases hc : P.parents j with
            | none => simp [factor, hc]
            | some parents => obtain ⟨f, m⟩ := parents; simp [factor, hc]
      _ = 1 := mass_one P p hp1 Finset.univ
