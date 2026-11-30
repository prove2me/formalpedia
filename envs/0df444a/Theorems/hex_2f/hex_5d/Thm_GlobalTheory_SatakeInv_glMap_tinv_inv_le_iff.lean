-- Prove2me | Theorems.hex_2f.hex_5d.Thm_GlobalTheory_SatakeInv_glMap_tinv_inv_le_iff
-- name    : GlobalTheory.SatakeInv.glMap_tinv_inv_le_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:50:54.827455+00:00
-- url     : https://prove2.me/theorems/2f5d61a6-9e9c-4435-801a-909757dccb6a
-- title:
--   Satake Inv: gl Map tinv inv le iff
-- statement:
--   The Satake Inv construction uses the gl Map tinv inv le iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsUnitarySphericalSatakeMultisetMapInv.lean#L114-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsUnitarySphericalSatakeMultisetMapInv.lean#L114-L118

import Mathlib
import Definitions.hex_fb.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RpowNegLeNormOfComponent
import Definitions.hex_51.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EsymmInvMulEsymmCard
import Definitions.hex_e6.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RelIndexGlMapStandardLatticeOfIntegralStatement
import Definitions.hex_dd.hex_07.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardQuotMatrixRangeDvrEqResiduePowCorankStatement
import Definitions.hex_16.hex_44.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsUnitarySphericalSatakeMultisetMapInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SatakeInv
open GlobalTheory.LatHecke GlobalTheory.RowSatakeBound Matrix
variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]
  [IsFractionRing O K] {r : ℕ}

theorem GlobalTheory.SatakeInv.glMap_tinv_inv_le_iff (A : GL (Fin r) K) :
    glMap (tinv A)⁻¹ (std O K r).1 ≤ (std O K r).1 ↔ glMap A (std O K r).1 ≤ (std O K r).1 := by sorry
