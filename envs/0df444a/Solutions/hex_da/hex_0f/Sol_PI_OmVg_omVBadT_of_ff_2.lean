-- Prove2me | solution 2 for PI.OmVg.omVBadT_of_ff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:27:36.360825+00:00
-- url     : https://prove2.me/submissions/27a24be6-6fd1-4661-b904-77ebd9bd3a05

import Mathlib
import Definitions.hex_fd.hex_e1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_LocalGramMatrixCorankOne
import Definitions.hex_ef.hex_74.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_OmVBadTOfRestX
import Definitions.hex_16.hex_86.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_OmVBadTOfFfX
import Theorems.hex_f8.hex_4c.Thm_PI_OmVg_redP_holds
import Theorems.hex_6d.hex_48.Thm_PI_OmVf_omVBadT_of_rest


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.OmVg
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocVol Formalism.L2.SG.TypedSets Formalism.L2.SG.Sub Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
  NumberField IsDedekindDomain PI.OmLocU PI.OmVd Formalism.L2.SG.Pf.NcVal.OmVSt
variable {D : D7} (X : HidaSetting D) (u' : D.what₂.Word) (ψ : AddChar (AF X.B.I.F) ℂ)
namespace PI.OmVg
theorem _root_.solution (hStd : OmVStd X ψ) (hLat : OmVLat X) (hGram : OmVGram X u')
    (hFI : FFInertB) (hFS : FFSplitB) : OmVBadT X u' ψ :=
  PI.OmVf.omVBadT_of_rest X u' ψ hStd hLat hGram (redP_holds X u' ψ) hFI hFS
end PI.OmVg
