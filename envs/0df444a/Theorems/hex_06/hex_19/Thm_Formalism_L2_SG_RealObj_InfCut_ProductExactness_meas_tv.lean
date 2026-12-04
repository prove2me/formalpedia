-- Prove2me | Theorems.hex_06.hex_19.Thm_Formalism_L2_SG_RealObj_InfCut_ProductExactness_meas_tv
-- name    : Formalism.L2.SG.RealObj.InfCut.ProductExactness.meas_tv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T15:08:31.902537+00:00
-- url     : https://prove2.me/theorems/0619a1c7-c035-5c53-95e5-46599bc890e9
-- title:
--   Product Exactness: meas tv
-- statement:
--   The Product Exactness construction uses the meas tv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/ZhatOfImages.lean#L97-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/ZhatOfImages.lean#L97-L100

import Mathlib
import Definitions.hex_85.hex_05.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JUMeasurableEmbedding
import Definitions.hex_19.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ZhatOfImages
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Topology
open scoped ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.ProductExactness
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries
variable {n r : ℕ} (ε : Fin n → Bool)
variable {α : Type*} [MeasurableSpace α]

theorem Formalism.L2.SG.RealObj.InfCut.ProductExactness.meas_tv (u : α → Fin n → ℂ) (ξ : α → ℂ) (hu : ∀ l, Measurable fun c => u c l) (hξ : Measurable ξ) :
    ∀ i j, Measurable fun c => tv ε (u c) (ξ c) i j := by sorry
