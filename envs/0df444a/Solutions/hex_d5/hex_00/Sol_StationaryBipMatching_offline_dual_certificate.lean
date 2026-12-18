-- Prove2me | solution 1 for StationaryBipMatching.offline_dual_certificate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T22:01:30.798855+00:00
-- url     : https://prove2.me/submissions/b1e8c009-e077-4b79-9392-320a3c65b366

import Definitions.hex_13.hex_cf.Def_StationaryBipMatching_LP
import Theorems.hex_8a.hex_2f.Thm_LP_strong_duality_matrix

open StationaryBipMatching Matrix
open scoped Classical
noncomputable section
namespace OfflineDual
variable {m k : ℕ}
abbrev E (m k : ℕ) := Fin m × Fin k
abbrev R (m k : ℕ) := Fin m ⊕ ((Fin k × Finset (Fin m)) ⊕ E m k)
def A (m k : ℕ) : Matrix (R m k) (E m k) ℝ :=
  fun row e => match row with
    | .inl i => if e.1 = i then 1 else 0
    | .inr (.inl (j,H)) => if e.2 = j ∧ e.1 ∈ H then 1 else 0
    | .inr (.inr e') => if e = e' then -1 else 0
def cap (M : Market m k) (j : Fin k) (H : Finset (Fin m)) :=
  M.onRate j * (1 - Real.exp (-(∑ i ∈ H, M.offRate i / M.patience i)))
def bound (M : Market m k) : R m k → ℝ
  | .inl i => M.offRate i
  | .inr (.inl (j,H)) => cap M j H
  | .inr (.inr _) => 0
lemma cap_nn (M : Market m k) (j : Fin k) (H : Finset (Fin m)) : 0 ≤ cap M j H :=
  mul_nonneg (M.onRate_pos j).le (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (Finset.sum_nonneg fun i _ => div_nonneg (M.offRate_pos i).le (M.patience_pos i).le))))
lemma rows (x : E m k → ℝ) :
    (∀ i, ((A m k) *ᵥ x) (.inl i) = ∑ j, x (i,j)) ∧
    (∀ j H, ((A m k) *ᵥ x) (.inr (.inl (j,H))) = ∑ i ∈ H,x (i,j)) ∧
    (∀ e, ((A m k) *ᵥ x) (.inr (.inr e)) = -x e) := by
  refine ⟨?_,?_,?_⟩
  · intro i;simp [mulVec,dotProduct,A,Fintype.sum_prod_type,ite_mul]
    rw [Finset.sum_comm];simp
  · intro j H
    simp only [mulVec,dotProduct,A,Fintype.sum_prod_type,ite_mul,one_mul,zero_mul]
    have he (i : Fin m) : (∑ l : Fin k, if l = j ∧ i ∈ H then x (i,l) else 0) =
        (if i ∈ H then x (i,j) else 0) := by by_cases h : i ∈ H <;> simp [h]
    simp_rw [he];simp [←Finset.sum_filter]
  · intro e;simp [mulVec,dotProduct,A,ite_mul]
lemma price (y : R m k → ℝ) (e : E m k) :
    ((A m k)ᵀ *ᵥ y) e = y (.inl e.1) +
      (∑ H : Finset (Fin m), if e.1 ∈ H then y (.inr (.inl (e.2,H))) else 0)
      - y (.inr (.inr e)) := by
  simp [mulVec,dotProduct,A,Fintype.sum_sum_type,Fintype.sum_prod_type,ite_mul,ite_and,
    Finset.sum_ite_irrel,sub_eq_add_neg,add_assoc]
end OfflineDual

open OfflineDual
theorem solution {m k : ℕ} (M : Market m k) :
    ∃ (x : LPSol m k) (a : Fin m → ℝ) (b : Fin k → Finset (Fin m) → ℝ),
      M.offFeasible x ∧ (∀ i, 0 ≤ a i) ∧ (∀ j H, 0 ≤ b j H) ∧
      (∀ i j, M.reward i j ≤ a i + ∑ H : Finset (Fin m), if i ∈ H then b j H else 0) ∧
      M.lpGain x = (∑ i, M.offRate i * a i) +
        ∑ j, ∑ H : Finset (Fin m), (M.onRate j * (1 - Real.exp (-(∑ i ∈ H, M.offRate i / M.patience i)))) * b j H := by
  let c := fun e : E m k => M.reward e.1 e.2
  let α := fun i => ∑ j, M.reward i j
  let init : R m k → ℝ := fun r => match r with
    | .inl i => α i
    | .inr (.inl _) => 0
    | .inr (.inr e) => α e.1 - c e
  have hD : ∃ y, 0 ≤ y ∧ (A m k)ᵀ *ᵥ y = c := by
    refine ⟨init,?_,?_⟩
    · rintro (i|p)
      · exact Finset.sum_nonneg fun j _ => M.reward_nonneg i j
      · rcases p with p|⟨i,j⟩
        · exact le_rfl
        · exact sub_nonneg.mpr (Finset.single_le_sum (fun a _ => M.reward_nonneg i a) (Finset.mem_univ j))
    · funext e;rw [price];simp [init]
  have hP : ∃ x, (A m k) *ᵥ x ≤ bound M := by
    refine ⟨0,?_⟩;rw [mulVec_zero];rintro (i|p)
    · exact (M.offRate_pos i).le
    · rcases p with ⟨j,H⟩|e
      · exact cap_nn M j H
      · exact le_rfl
  obtain ⟨z,y,hz,hy,he,hv,_⟩ := LP.strong_duality_matrix (A m k) (bound M) c hP hD
  let x : LPSol m k := ⟨fun i j => z (i,j),fun i => M.offRate i - ∑ j,z (i,j)⟩
  have hrows := rows z
  refine ⟨x,fun i => y (.inl i),fun j H => y (.inr (.inl (j,H))),?_,
    fun i => hy _,fun j H => hy _,?_,?_⟩
  · refine ⟨fun i => sub_add_cancel ..,fun j H => ?_,fun i j => ?_,fun i => ?_⟩
    · exact (hrows.2.1 j H) ▸ hz (.inr (.inl (j,H)))
    · have h := hz (.inr (.inr (i,j)))
      rw [hrows.2.2] at h
      exact neg_nonpos.mp h
    · exact sub_nonneg.mpr ((hrows.1 i) ▸ hz (.inl i))
  · intro i j;have h := congrFun he (i,j)
    rw [price] at h
    change c (i,j) ≤ _
    rw [←h];exact sub_le_self _ (hy _)
  · simpa [Market.lpGain,x,c,dotProduct,Fintype.sum_sum_type,Fintype.sum_prod_type,bound,cap] using hv
