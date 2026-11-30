-- Prove2me | Theorems.hex_48.hex_69.Thm_GlobalTheory_ArchLen_hermForm_block
-- name    : GlobalTheory.ArchLen.hermForm_block
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:24:24.756869+00:00
-- url     : https://prove2.me/theorems/48693621-9447-5e03-9dd6-ce7d1a6d5736
-- title:
--   Arch Len: herm Form block
-- statement:
--   The Arch Len construction uses the herm Form block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/HermFormRsmulRight.lean#L55-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/HermFormRsmulRight.lean#L55-L68

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_f7.hex_94.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FramePeriodsAlongIsotropicFlowAndBlockChangeStatement
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RiemannFormFramePeriodsEqMajorantStatement
import Definitions.hex_08.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HermFormRsmulRight
import Theorems.hex_9e.hex_22.Thm_GlobalTheory_FramePeriod_hermForm_block

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open scoped LaurentSeries
open scoped Classical
open GlobalTheory GlobalTheory.ArchLen

theorem GlobalTheory.ArchLen.hermForm_block {g : ℕ} {ι : Type} (ty : Fin g → ι) (Hm : Matrix (Fin g) (Fin g) ℂ)
    (hb : ∀ i j, ty i ≠ ty j → Hm i j = 0) (p : ι → Prop) [DecidablePred p] (z : Fin g → ℂ) :
    hermForm Hm (fun j => if p (ty j) then z j else 0) (fun j => if p (ty j) then z j else 0) =
      ∑ i, if p (ty i) then ∑ j, z i * Hm i j * (starRingEnd ℂ) (z j) else 0 := by sorry
