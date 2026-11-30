-- Prove2me | solution 1 for GlobalTheory.PeterssonRigid.conjT_isHermitian
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:13:55.443644+00:00
-- url     : https://prove2.me/submissions/5f6a6346-e236-4839-8e28-4403f311c2a9

import Mathlib
import Definitions.hex_aa.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsProbabilityMeasureAutQuotientNormalized
import Definitions.hex_6e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsometryApplyEqOfFormSubNeZero
import Definitions.hex_eb.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_UnitFrameRealUnitaryOrbitGramRigid

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open MeasureTheory Topology Matrix NumberField ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHaarVolume
open scoped ENNReal
open GlobalTheory GlobalTheory.PeterssonRigid
namespace GlobalTheory.PeterssonRigid
theorem _root_.solution {r : ℕ} {M : Matrix (Fin r) (Fin r) ℂ} (hM : M.IsHermitian)
    (x : Matrix (Fin r) (Fin r) ℂ) : (xᵀ * M * x.map (starRingEnd ℂ)).IsHermitian := by
  have h := Matrix.isHermitian_mul_mul_conjTranspose xᵀ hM
  have e : (xᵀ)ᴴ = x.map (starRingEnd ℂ) := by ext a b; rfl
  rwa [e] at h
end GlobalTheory.PeterssonRigid
