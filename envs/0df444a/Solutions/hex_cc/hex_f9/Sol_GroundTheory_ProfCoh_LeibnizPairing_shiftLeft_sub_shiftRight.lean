-- Prove2me | solution 1 for GroundTheory.ProfCoh.LeibnizPairing.shiftLeft_sub_shiftRight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:49:19.087141+00:00
-- url     : https://prove2.me/submissions/ccf88bc4-4030-4833-9800-4910b6267f28

import Mathlib
import Definitions.hex_1d.hex_72.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_ConePairing
import Definitions.hex_56.hex_e9.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_ConeSymmetry

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory Limits
universe u
variable {k : Type u} [CommRing k]
open GroundTheory.ProfCoh.LeibnizPairing
variable {LA LB LC : CochainComplex (ModuleCat.{u} k) ℕ} (μLL : LeibnizPairing LA LB LC)
variable {KA KB KC LA' LB' : CochainComplex (ModuleCat.{u} k) ℕ} {fA : KA ⟶ LA} {fB : KB ⟶ LB}
  (ρA : KA ⟶ LA') (ρB : KB ⟶ LB') (μL : LeibnizPairing LA LB' LC) (μR : LeibnizPairing LA' LB LC)
  (hLL : ∀ {r s n : ℕ} (h : r + s = n) (u : LA.X r) (y : KB.X s),
    μL.μ h u ((ρB.f s).hom y) = μLL.μ h u ((fB.f s).hom y))
  (hRR : ∀ {r s n : ℕ} (h : r + s = n) (x : KA.X r) (w : LB.X s),
    μR.μ h ((ρA.f r).hom x) w = μLL.μ h ((fA.f r).hom x) w)
include hLL hRR
namespace GroundTheory.ProfCoh.LeibnizPairing
theorem _root_.solution {r s m : ℕ} (h : r + s = m + 1) (x : KA.X r)
    (b : shiftNegOneX LA r) (y : KB.X s) (c : shiftNegOneX LB s)
    (hx : shiftNegOneSucc LA r ((fA.f r).hom x) + (shiftNegOneD LA r).hom b = 0)
    (hy : shiftNegOneSucc LB s ((fB.f s).hom y) + (shiftNegOneD LB s).hom c = 0) :
    μL.shiftLeft r s (m + 1) h b ((ρB.f s).hom y) -
        (-1 : k) ^ r • μR.shiftRight r s (m + 1) h ((ρA.f r).hom x) c =
      (shiftNegOneD LC m).hom ((-1 : k) ^ r • μLL.shiftBoth r s m h b c) := by
  cases r with
  | zero =>
    have hx' : (fA.f 0).hom x = 0 := by
      have e : (shiftNegOneD LA 0).hom b = 0 := rfl
      rw [e, add_zero] at hx
      exact hx
    have e1 : μL.shiftLeft 0 s (m + 1) h b ((ρB.f s).hom y) = 0 := rfl
    have e2 : μLL.shiftBoth 0 s m h b c = 0 := rfl
    rw [e1, e2, smul_zero, map_zero, zero_sub, neg_eq_zero]
    clear e1 e2 hy
    cases s with
    | zero =>
      have e : μR.shiftRight 0 0 (m + 1) h = 0 := rfl
      rw [e, LinearMap.zero_apply, LinearMap.zero_apply, smul_zero]
    | succ s =>
      revert c
      intro (c : LB.X s)
      change (-1 : k) ^ 0 • μR.μ (show 0 + s = m by omega) ((ρA.f 0).hom x) c = 0
      rw [hRR, hx', map_zero, LinearMap.zero_apply, smul_zero]
  | succ r =>
    cases s with
    | zero =>
      have hy' : (fB.f 0).hom y = 0 := by
        have e : (shiftNegOneD LB 0).hom c = 0 := rfl
        rw [e, add_zero] at hy
        exact hy
      have e1 : μR.shiftRight (r + 1) 0 (m + 1) h ((ρA.f (r + 1)).hom x) c = 0 := rfl
      have e2 : μLL.shiftBoth (r + 1) 0 m h b c = 0 := rfl
      rw [e1, e2, smul_zero, smul_zero, map_zero, sub_zero]
      clear e1 e2 hx
      revert b
      intro (b : LA.X r)
      change μL.μ (show r + 0 = m by omega) b ((ρB.f 0).hom y) = 0
      rw [hLL, hy', map_zero]
    | succ s =>
      obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨r + s, by omega⟩
      revert b hx c hy
      intro (b : LA.X r) hx (c : LB.X s) hy
      have hx' : (fA.f (r + 1)).hom x = (LA.d r (r + 1)).hom b := by
        have e : ((fA.f (r + 1)).hom x : LA.X (r + 1)) + -(LA.d r (r + 1)).hom b = 0 := hx
        exact add_neg_eq_zero.1 e
      have hy' : (fB.f (s + 1)).hom y = (LB.d s (s + 1)).hom c := by
        have e : ((fB.f (s + 1)).hom y : LB.X (s + 1)) + -(LB.d s (s + 1)).hom c = 0 := hy
        exact add_neg_eq_zero.1 e
      change μL.μ (show r + (s + 1) = m + 1 by omega) b ((ρB.f (s + 1)).hom y) -
          (-1 : k) ^ (r + 1) • μR.μ (show r + 1 + s = m + 1 by omega) ((ρA.f (r + 1)).hom x) c =
        -(LC.d m (m + 1)).hom ((-1 : k) ^ (r + 1) • μLL.μ (show r + s = m by omega) b c)
      have e2 : (-1 : k) ^ (r + 1) * (-1 : k) ^ r = -1 := by
        rw [← pow_add, show r + 1 + r = 2 * r + 1 by omega, pow_succ, pow_mul, neg_one_sq, one_pow,
          one_mul]
      rw [hLL, hRR, hx', hy', map_smul, μLL.leibniz, smul_add, smul_smul, e2, neg_one_smul,
        neg_add, neg_neg]
      abel
end GroundTheory.ProfCoh.LeibnizPairing
