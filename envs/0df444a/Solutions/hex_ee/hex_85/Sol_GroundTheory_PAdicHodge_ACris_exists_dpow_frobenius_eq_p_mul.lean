-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.exists_dpow_frobenius_eq_p_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T11:58:08.810178+00:00
-- url     : https://prove2.me/submissions/78b8bd1f-c6e7-4b43-9825-35424b04b6e2

import Mathlib
import Definitions.hex_0b.hex_05.Def_GroundTheory_PAdicHodge_ACrisBdRGalois
import Definitions.hex_0a.hex_04.Def_GroundTheory_PAdicHodge_UnramifiedClosure
import Definitions.hex_2d.hex_ee.Def_GroundTheory_PAdicHodge_ACrisFrobFixed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open _root_.WittVector
open GroundTheory.PAdicHodge.ACris
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidField K p]
local notation "𝒪" => normInteger K
local notation "𝒪♭" => PreTilt (normInteger K) p
local notation "θ" => fontaineTheta (normInteger K) p
local notation "𝔸" => Localization.Away (p : AInf K p)
local notation "φ" => WittVector.frobeniusEquiv p (PreTilt (normInteger K) p)
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution {x : AInf K p} (hx : x ∈ RingHom.ker θ) {n : ℕ}
    (hn : n ≠ 0) : ∃ z ∈ ACrisZero K p, dpow n (φ x) = (p : 𝔸) * z := by
  obtain ⟨y, hy⟩ := exists_frobenius_eq x
  set b : 𝔸 := ((p - 1).factorial : 𝔸) * dpow p x + algebraMap (AInf K p) 𝔸 y
  have hb : b ∈ ACrisZero K p :=
    add_mem (Subalgebra.mul_mem _ (Subalgebra.natCast_mem _ _) (dpow_mem hx p))
      (Subalgebra.algebraMap_mem _ y)
  have hpb : (p : 𝔸) * b = algebraMap (AInf K p) 𝔸 (φ x) := by
    have h1 : ((p : ℕ) : 𝔸) * ((p - 1).factorial : 𝔸) = (p.factorial : 𝔸) := by
      rw [← Nat.cast_mul, Nat.mul_factorial_pred hp.out.ne_zero]
    rw [hy, map_add, map_mul, map_pow, map_natCast, mul_add, ← mul_assoc, h1, factorial_mul_dpow]
  have hv : (n.factorial).factorization p ≤ n - 1 := by
    rw [Nat.factorization_def _ hp.out]
    have := padicValNat_factorial_lt_of_ne_zero p hn
    omega
  obtain ⟨c, hc⟩ := exists_natCast_mul_eq_pow (K := K) (p := p) (Nat.factorial_ne_zero n) hv
  refine ⟨algebraMap (AInf K p) 𝔸 c * b ^ n, Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ c)
    (Subalgebra.pow_mem _ hb n), ?_⟩
  rw [dpow_eq_iff, ← hpb, mul_pow]
  have h2 : (n.factorial : 𝔸) * algebraMap (AInf K p) 𝔸 c = (p : 𝔸) ^ (n - 1) := by
    rw [← map_natCast (algebraMap (AInf K p) 𝔸), ← map_mul, hc, map_pow, map_natCast]
  calc (n.factorial : 𝔸) * ((p : 𝔸) * (algebraMap (AInf K p) 𝔸 c * b ^ n))
      = (p : 𝔸) * ((n.factorial : 𝔸) * algebraMap (AInf K p) 𝔸 c) * b ^ n := by ring
    _ = (p : 𝔸) ^ n * b ^ n := by
        rw [h2, ← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hn)]
end GroundTheory.PAdicHodge.ACris
