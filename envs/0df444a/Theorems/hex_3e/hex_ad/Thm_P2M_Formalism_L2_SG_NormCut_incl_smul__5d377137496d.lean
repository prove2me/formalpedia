-- Prove2me | Theorems.hex_3e.hex_ad.Thm_P2M_Formalism_L2_SG_NormCut_incl_smul__5d377137496d
-- name    : P2M_Formalism_L2_SG_NormCut_incl_smul__5d377137496d
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T08:27:02.124047+00:00
-- url     : https://prove2.me/theorems/3eadd232-7976-5dbc-806a-06b044bdebbb
-- title:
--   P2 M Formalism L2 SG Norm Cut incl smul  5d377137496d: P2 M Formalism L2 SG Norm Cut incl smul  5d377137496d
-- statement:
--   The P2 M Formalism L2 SG Norm Cut incl smul  5d377137496d construction uses the P2 M Formalism L2 SG Norm Cut incl smul  5d377137496d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/AdmNPf.lean#L84-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/AdmNPf.lean#L84-L87

import Mathlib
import Definitions.hex_50.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_HermitianModuleBetaCongruence
import Definitions.hex_ed.hex_bf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_AdmNPf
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

theorem P2M_Formalism_L2_SG_NormCut_incl_smul__5d377137496d (c : X.B.I.E) (x : Fin X.B.I.n → X.B.I.E) :
    incl X.B.I (c • x) = Formalism.UG.inclE (F := X.B.I.F) (Af X.B.I.F) c • incl X.B.I x := by sorry

alias «Formalism».«L2».«SG».«NormCut».«incl_smul'» := P2M_Formalism_L2_SG_NormCut_incl_smul__5d377137496d
