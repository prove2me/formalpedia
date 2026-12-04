-- Prove2me | Theorems.hex_03.hex_a9.Thm_Formalism_L2_SG_Pf_NcVal_OmVSt_OmW_yTup_z_mem
-- name    : Formalism.L2.SG.Pf.NcVal.OmVSt.OmW.yTup_z_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:37:06.687423+00:00
-- url     : https://prove2.me/theorems/03a9b69e-36cc-5556-a158-f8f739433225
-- title:
--   Om W: y Tup z mem
-- statement:
--   The Om W construction uses the y Tup z mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ValuationLocalVolumes/FrameVectorMemBaseLattice.lean#L25-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ValuationLocalVolumes/FrameVectorMemBaseLattice.lean#L25-L37

import Mathlib
import Definitions.hex_83.hex_03.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_HRSmulERight
import Definitions.hex_8b.hex_72.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_FrameVectorMemBaseLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcVal Formalism.L2.SG.Pf.NcVal.OmVSt Formalism.L2.SG.Pf.NcVal.OmVSt.OmW
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocVol Formalism.L2.SG.TypedSets Formalism.L2.SG.Sub Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
  NumberField IsDedekindDomain
open scoped TensorProduct
variable {D : D7} (X : HidaSetting D) (u' : D.what₂.Word)

theorem Formalism.L2.SG.Pf.NcVal.OmVSt.OmW.yTup_z_mem (v : PlX X) : yTup X u' v (zi (D := D)) ∈ latLoc (E := X.B.I.E) v (abelian₂ X) := by sorry
