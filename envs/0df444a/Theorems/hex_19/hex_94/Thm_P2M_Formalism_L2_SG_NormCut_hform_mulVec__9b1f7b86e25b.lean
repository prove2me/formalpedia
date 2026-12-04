-- Prove2me | Theorems.hex_19.hex_94.Thm_P2M_Formalism_L2_SG_NormCut_hform_mulVec__9b1f7b86e25b
-- name    : P2M_Formalism_L2_SG_NormCut_hform_mulVec__9b1f7b86e25b
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T10:01:20.619241+00:00
-- url     : https://prove2.me/theorems/199427f4-e923-5a88-8945-a405fcf63cf7
-- title:
--   P2 M Formalism L2 SG Norm Cut hform mul Vec  9b1f7b86e25b: P2 M Formalism L2 SG Norm Cut hform mul Vec  9b1f7b86e25b
-- statement:
--   The P2 M Formalism L2 SG Norm Cut hform mul Vec  9b1f7b86e25b construction uses the P2 M Formalism L2 SG Norm Cut hform mul Vec  9b1f7b86e25b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/ParCols.lean#L19-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/ParCols.lean#L19-L31

import Mathlib
import Definitions.hex_88.hex_30.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LeviMul
import Definitions.hex_21.hex_83.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_DualCoords
import Definitions.hex_40.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ParCols
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate TensorProduct
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Matrix Formalism.L2.SG.TermOp Formalism.L2.SG.HidaSetting
  Formalism.L2.SG.Pf.unitaryCongruence
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NormCut
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)

theorem P2M_Formalism_L2_SG_NormCut_hform_mulVec__9b1f7b86e25b {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n] (σ : A →+* A)
    (J M : Matrix n n A) (hM : Formalism.UG.cT σ M * J * M = J) (x y : n → A) :
    Formalism.UG.hform σ J (M *ᵥ x) (M *ᵥ y) = Formalism.UG.hform σ J x y := by sorry

alias «Formalism».«L2».«SG».«NormCut».«hform_mulVec'» := P2M_Formalism_L2_SG_NormCut_hform_mulVec__9b1f7b86e25b
