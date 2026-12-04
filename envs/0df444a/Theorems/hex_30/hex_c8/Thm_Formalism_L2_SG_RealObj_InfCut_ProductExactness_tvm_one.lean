-- Prove2me | Theorems.hex_30.hex_c8.Thm_Formalism_L2_SG_RealObj_InfCut_ProductExactness_tvm_one
-- name    : Formalism.L2.SG.RealObj.InfCut.ProductExactness.tvm_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T14:47:11.049477+00:00
-- url     : https://prove2.me/theorems/30c827d7-3b82-53b4-b7a8-7b0707a413c4
-- title:
--   Product Exactness: tvm one
-- statement:
--   The Product Exactness construction uses the tvm one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/ScalarFrameWZeroExists.lean#L261-L267
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/ScalarFrameWZeroExists.lean#L261-L267

import Mathlib
import Definitions.hex_e3.hex_2f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ProductExactness
import Definitions.hex_ca.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_UnitaryIsometries
import Definitions.hex_c2.hex_c4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFrameWZeroExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexConjugate ComplexOrder
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.ProductExactness
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries
variable {n : ℕ} (ε : Fin n → Bool) {ι : Type} [Fintype ι] [DecidableEq ι]

theorem Formalism.L2.SG.RealObj.InfCut.ProductExactness.tvm_one (u : ι → Fin n → ℂ) (ξ : ι → ℂ) (j : ι) {v : Fin n → ℂ} (hj : ξ j * hJ ε (u j) v = 1)
    (hv : ∀ b, b ≠ j → hJ ε (u b) v = 0) : tvm ε u ξ *ᵥ v = v - u j := by sorry
