-- Prove2me | solution 1 for IntegerBoxSieve.card_mul_div_pow_le_boxCount
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T20:51:58.336707+00:00
-- url     : https://prove2.me/submissions/422dd57d-3e94-4855-83e8-f447a54019c2

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_21.hex_1a.Def_FourCubesMinimum_FourCubes_IntegerBoxSieve

set_option autoImplicit false


section



namespace IntegerBoxSieve



private theorem mem_box {σ : Type*} [Fintype σ] {s : σ → ℤ} {N : ℕ} :
    s ∈ box σ N ↔ ∀ i, -(N : ℤ) ≤ s i ∧ s i ≤ (N : ℤ) := by
  classical
  simp only [box,Fintype.mem_piFinset,Finset.mem_Icc]









/-- Each residue occurs in each complete block of length `m` in the
coordinate interval. The incomplete blocks may be discarded. -/
theorem _root_.solution {σ : Type*} [Fintype σ] (m : ℕ) [NeZero m]
    (A : Finset (σ → ZMod m)) (N : ℕ) :
    A.card * ((2*N+1)/m)^Fintype.card σ ≤ boxCount (fun s => reduce m s ∈ A) N := by
  classical
  let q := (2*N+1)/m
  let F (z : (σ → ZMod m) × (σ → Fin q)) (i : σ) : ℤ :=
    (m : ℤ)*(z.2 i).val + (z.1 i + (N : ZMod m)).val - (N : ℤ)
  have hred (z : (σ → ZMod m) × (σ → Fin q)) : reduce m (F z) = z.1 := by
    funext i
    simp [reduce,F,ZMod.natCast_val]
  have hfit (z : (σ → ZMod m) × (σ → Fin q)) : F z ∈ box σ N := by
    apply mem_box.mpr
    intro i
    have hk : m*((z.2 i).val+1) ≤ 2*N+1 :=
      (Nat.mul_le_mul_left m (Nat.succ_le_of_lt (z.2 i).isLt)).trans (Nat.mul_div_le _ _)
    have hval := ZMod.val_lt (z.1 i + (N : ZMod m))
    have hu : m*(z.2 i).val + (z.1 i + (N : ZMod m)).val < 2*N+1 :=
      (Nat.add_lt_add_left hval _).trans_le (by rwa [← Nat.mul_succ])
    have hu' : (m : ℤ)*(z.2 i).val + (z.1 i + (N : ZMod m)).val < (2*N+1 : ℕ) := by
      exact_mod_cast hu
    dsimp only [F]
    constructor
    · have hz : (0 : ℤ) ≤ (m : ℤ)*(z.2 i).val := by positivity
      omega
    · omega
  have hinj : Function.Injective F := by
    rintro ⟨a,u⟩ ⟨b,v⟩ h
    have hab : a = b := (hred _).symm.trans ((congrArg (reduce m) h).trans (hred _))
    subst b
    congr 1
    funext i
    have hi := congrFun h i
    dsimp only [F] at hi
    have hm : (m : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (NeZero.ne m)
    have he : (m : ℤ)*(u i).val = (m : ℤ)*(v i).val := by omega
    apply Fin.ext
    exact_mod_cast (mul_left_cancel₀ hm he)
  have hcard : (A ×ˢ (Finset.univ : Finset (σ → Fin q))).card ≤
      (@Finset.filter _ (fun s => reduce m s ∈ A) (Classical.decPred _) (box σ N)).card := by
    apply Finset.card_le_card_of_injOn F
    · intro z hz
      simpa only [Finset.mem_coe,Finset.mem_filter,hred] using
        (show F z ∈ box σ N ∧ z.1 ∈ A from ⟨hfit z,(Finset.mem_product.mp hz).1⟩)
    · exact hinj.injOn
  simpa only [Finset.card_product,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,boxCount,q] using hcard

















end IntegerBoxSieve

end
