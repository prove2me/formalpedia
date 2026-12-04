-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WABridge.exists_limit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:09:46.121618+00:00
-- url     : https://prove2.me/submissions/287c9aec-041d-4f97-a01c-69273cb3b36c

import Mathlib
import Definitions.hex_23.hex_1e.Def_GroundTheory_PAdicHodge_WAEval
import Definitions.hex_0b.hex_05.Def_GroundTheory_PAdicHodge_ACrisBdRGalois
import Definitions.hex_46.hex_f8.Def_GroundTheory_PAdicHodge_InstMulSemiringActionGalPlus
import Definitions.hex_09.hex_92.Def_GroundTheory_PAdicHodge_BCrisNewtonApprox
import Definitions.hex_a4.hex_88.Def_GroundTheory_PAdicHodge_WABridgeCris
import Theorems.hex_08.hex_83.Thm_GroundTheory_PAdicHodge_PhiModule_UnitOrd_map_pow
import Theorems.hex_fb.hex_b7.Thm_GroundTheory_PAdicHodge_smodEq_span_singleton_pow_iff
import Theorems.hex_f8.hex_2f.Thm_P2M_GroundTheory_Variant__N1_smodEq_span_singleton_pow_iff_1a3f4e200796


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
open GroundTheory.PAdicHodge.WABridge
open _root_.WittVector WittTilt WAEval TeichLift ACris PhiGamma IsPerfectoidField
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "θ" => fontaineTheta (normInteger ℂ_[p]) p
set_option maxHeartbeats 1000000
namespace GroundTheory.PAdicHodge.WABridge
theorem _root_.solution (t : ℕ → ACrisZero ℂ_[p] p)
    (ht : ∀ N N', N ≤ N' → ∃ d : ACrisZero ℂ_[p] p, t N - t N' = (p : ACrisZero ℂ_[p] p) ^ N * d) :
    ∃ c : ACris ℂ_[p] p, ∀ N, ∃ d : ACris ℂ_[p] p,
      c - algebraMap _ (ACris ℂ_[p] p) (t N) = (p : ACris ℂ_[p] p) ^ N * d := by
  have hprec : IsPrecomplete (Ideal.span {(p : ACris ℂ_[p] p)}) (ACris ℂ_[p] p) := inferInstance
  have key : ∀ m n : ℕ, m ≤ n → (p : ACris ℂ_[p] p) ^ m ∣
      algebraMap (ACrisZero ℂ_[p] p) (ACris ℂ_[p] p) (t m) -
        algebraMap (ACrisZero ℂ_[p] p) (ACris ℂ_[p] p) (t n) := by
    intro m n hmn
    obtain ⟨d, hd⟩ := ht m n hmn
    refine ⟨algebraMap (ACrisZero ℂ_[p] p) (ACris ℂ_[p] p) d, ?_⟩
    rw [← map_sub, hd, map_mul, map_pow, map_natCast]
  obtain ⟨L, hL⟩ := hprec.prec (f := fun N => algebraMap (ACrisZero ℂ_[p] p) (ACris ℂ_[p] p) (t N))
    (fun {m n} hmn => (smodEq_span_singleton_pow_iff _ _ _ _).2 (key m n hmn))
  refine ⟨L, fun N => ?_⟩
  obtain ⟨d, hd⟩ := (smodEq_span_singleton_pow_iff _ _ _ _).1 (hL N)
  refine ⟨-d, ?_⟩
  rw [mul_neg, ← hd]; ring
end GroundTheory.PAdicHodge.WABridge
