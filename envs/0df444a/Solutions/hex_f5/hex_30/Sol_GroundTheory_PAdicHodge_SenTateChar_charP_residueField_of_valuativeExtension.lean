-- Prove2me | solution 1 for GroundTheory.PAdicHodge.SenTateChar.charP_residueField_of_valuativeExtension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:40:33.465639+00:00
-- url     : https://prove2.me/submissions/e0c1f4b1-0d29-4211-92d1-1d46ee901c43

import Mathlib
import Definitions.hex_0b.hex_99.Def_GroundTheory_LocalFields_PadicExp
import Definitions.hex_82.hex_f9.Def_GroundTheory_LocalFields_UnitsPowers
import Definitions.hex_71.hex_39.Def_GroundTheory_LocalFields_PrincipalUnitsModule
import Definitions.hex_b1.hex_e4.Def_GroundTheory_PAdicHodge_FieldOfNormsRam
import Definitions.hex_8c.hex_41.Def_GroundTheory_LocalFields_Examples
import Definitions.hex_03.hex_75.Def_GroundTheory_PAdicHodge_SenTateCharUnitPow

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
open GroundTheory.PAdicHodge.SenTateChar
open GroundTheory.LocalField ValuativeRel IsLocalRing
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable (p : ℕ) [hp : Fact p.Prime]
namespace GroundTheory.PAdicHodge.SenTateChar
theorem _root_.solution (F : Type*) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Algebra ℚ_[p] F]
    [ValuativeExtension ℚ_[p] F] : CharP 𝓀[F] p := by
  refine (CharP.charP_iff_prime_eq_zero hp.out).mpr ?_
  rw [← map_natCast (IsLocalRing.residue 𝒪[F]), IsLocalRing.residue_eq_zero_iff,
    IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    Valuation.Integer.not_isUnit_iff_valuation_lt_one]
  have hq : ¬ ((1 : ℚ_[p]) ≤ᵥ (p : ℚ_[p])) := by
    rw [Valuation.Compatible.vle_iff_le (v := Padic.mulValuation),
      GroundTheory.LocalField.Padic.mulValuation_le_iff_norm_le, norm_one, Padic.norm_p]
    exact not_le.2 (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt))
  have hF : ¬ ((1 : F) ≤ᵥ (p : F)) := by
    intro h
    apply hq
    rw [← ValuativeExtension.vle_iff_vle (A := ℚ_[p]) (B := F), map_one, map_natCast]
    exact h
  have e : (((p : 𝒪[F]) : F)) = (p : F) := by push_cast; rfl
  rw [e, ← map_one (valuation F)]
  exact lt_of_not_ge fun h => hF ((Valuation.vle_iff_le (valuation F)).2 h)
end GroundTheory.PAdicHodge.SenTateChar
