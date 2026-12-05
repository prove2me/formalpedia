-- Prove2me | Theorems.hex_0c.hex_77.Thm_GlobalTheory_T_selfDualLatticeCoordinates_image_iff_preserved
-- name    : GlobalTheory.T.selfDualLatticeCoordinates_image_iff_preserved
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:35:28.324957+00:00
-- url     : https://prove2.me/theorems/0c7740c0-e2ff-5c26-b0dd-aaa09cb6288c
-- title:
--   T: self Dual Lattice Coordinates image iff preserved
-- statement:
--   The T construction uses the self Dual Lattice Coordinates image iff preserved property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SelfDualLatticeCoordinatesImageIffPreservedStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SelfDualLatticeCoordinatesImageIffPreservedStatement.lean#L9-L10

import Mathlib
import Definitions.hex_f4.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SelfDualLatticeCoordinatesImageIffPreserved
import Mathlib
import Definitions.hex_d7.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoordEquivSymmApply
import Definitions.hex_56.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SelfDualLatticeCoordinatesImageIffPreservedStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open Matrix MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf Formalism.L2.SG.PoincareInHH.PoincareSetting GlobalTheory.CovDom GlobalTheory.CovDomGrp
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.selfDualLatticeCoordinates_image_iff_preserved : ∀ {D : D7} (X : HidaSetting D) (n : (VS D).V ≃ₗ[D.host.E] (VS D).V) (γ : Matrix (Fin (2 * D.R.rS + D.R.k + 1)) (Fin (2 * D.R.rS + D.R.k + 1)) D.host.E), (∀ y, crdH X (n y) = γ *ᵥ crdH X y) → (GlobalTheory.SgGlob.latMap γ (Lc X) = Lc X ↔ Formalism.HermitianLatticesTheory.gmap n (VS D).L0 = (VS D).L0) := by sorry
