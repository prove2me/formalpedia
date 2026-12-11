-- Prove2me | solution 1 for FourCubes.Recovery.exists_good_order
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-11T19:27:32.33634+00:00
-- url     : https://prove2.me/submissions/483533ba-329a-4a25-a3f7-84c5fb43b0da

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Definitions.hex_14.hex_af.Def_FourCubes_Forward
import Definitions.hex_b1.hex_91.Def_FourCubes_Ordered

set_option autoImplicit false


namespace FourCubes
namespace Recovery





private theorem res_val (x : ℤ) : ((res x).val : ℤ) = x % 3 := by
  simp only [res]
  omega

private theorem res_mod (x : ℤ) : x ≡ ((res x).val : ℤ) [ZMOD 3] := by
  unfold Int.ModEq
  rw [res_val, Int.emod_emod]



private theorem signed_bounds : ∀ a : Fin 3, -1 ≤ signed a ∧ signed a ≤ 1 := by decide

private theorem signed_cube : ∀ a : Fin 3, (a.val : ℤ)^3 ≡ signed a [ZMOD 9] := by decide

private theorem cube_mod (x : ℤ) : x^3 ≡ signed (res x) [ZMOD 9] := by
  apply Int.ModEq.trans _ (signed_cube (res x))
  rw [res_val, Int.modEq_iff_dvd]
  let a := x / 3
  let b := x % 3
  have hx : 3*a+b=x := by omega
  refine ⟨-(a*b^2+3*a^2*b+3*a^3), ?_⟩
  change b^3-x^3 = _
  calc
    _ = b^3-(3*a+b)^3 := congrArg (fun y : ℤ => b^3-y^3) hx.symm
    _ = _ := by ring

private theorem signed_balance (q : Quadruple ℤ) (h : q.cubeSum = 0) :
    signed (res q.x)+signed (res q.y)+signed (res q.z)+signed (res q.w)=0 := by
  have hm := (((cube_mod q.x).add (cube_mod q.y)).add (cube_mod q.z)).add (cube_mod q.w)
  change q.x^3+q.y^3+q.z^3+q.w^3=0 at h
  rw [h, Int.modEq_iff_dvd, sub_zero] at hm
  obtain ⟨k,hk⟩ := hm
  have h1 := signed_bounds (res q.x)
  have h2 := signed_bounds (res q.y)
  have h3 := signed_bounds (res q.z)
  have h4 := signed_bounds (res q.w)
  omega



private theorem finite_order :
    ∀ a b c d : Fin 3,
      signed a + signed b + signed c + signed d = 0 →
      ¬ (a.val = 0 ∧ b.val = 0 ∧ c.val = 0 ∧ d.val = 0) →
      GoodOrder (fromResidues a b c d) ∨ GoodOrder (fromResidues a c d b) ∨
      GoodOrder (fromResidues a d b c) := by
  unfold GoodOrder
  decide

private theorem lift_order (q : Quadruple ℤ)
    (h : GoodOrder (fromResidues (res q.x) (res q.y) (res q.z) (res q.w))) :
    GoodOrder q := by
  rcases h with ⟨ha,hb,hc⟩
  have hx := res_mod q.x
  have hy := res_mod q.y
  have hz := res_mod q.z
  have hw := res_mod q.w
  exact ⟨(hx.add hy).trans ha, (hx.add hz).trans (hb.trans (hy.neg.sub hw).symm),
    fun hh => hc ((hx.add hz).symm.trans hh)⟩



end Recovery
end FourCubes

open FourCubes
open FourCubes.Recovery

theorem solution (q : Quadruple ℤ) (h : q.cubeSum = 0)
    (hn : ¬ ((3 : ℤ) ∣ q.x ∧ (3 : ℤ) ∣ q.y ∧ (3 : ℤ) ∣ q.z ∧ (3 : ℤ) ∣ q.w)) :
    GoodOrder q ∨ GoodOrder q.rotate ∨ GoodOrder q.rotate.rotate := by
  have hr : ¬ ((res q.x).val = 0 ∧ (res q.y).val = 0 ∧ (res q.z).val = 0 ∧ (res q.w).val = 0) := by
    intro ⟨h1,h2,h3,h4⟩
    apply hn
    simp only [Int.dvd_iff_emod_eq_zero, ← res_val]
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3, by exact_mod_cast h4⟩
  rcases finite_order _ _ _ _ (signed_balance q h) hr with hq | hq | hq
  · exact Or.inl (lift_order q hq)
  · exact Or.inr (Or.inl (lift_order q.rotate hq))
  · exact Or.inr (Or.inr (lift_order q.rotate.rotate hq))
