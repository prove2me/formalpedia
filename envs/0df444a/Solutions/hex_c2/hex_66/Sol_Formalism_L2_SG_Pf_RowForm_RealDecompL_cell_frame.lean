-- Prove2me | solution 1 for Formalism.L2.SG.Pf.RowForm.RealDecompL.cell_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T16:12:07.76898+00:00
-- url     : https://prove2.me/submissions/3b5baf9f-83ea-40da-b6cb-5672f4dec32c

import Mathlib
import Definitions.hex_b3.hex_31.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RealDecompW
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_bd.hex_51.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RealDecompL
import Theorems.hex_a6.hex_ff.Thm_Formalism_L2_SG_Pf_cell_function_holds
import Theorems.hex_f6.hex_c0.Thm_Formalism_L2_SG_Pf_cell_rep_iff
import Theorems.hex_68.hex_90.Thm_Formalism_L2_SG_TermDef_rep_mk
import Theorems.hex_3c.hex_32.Thm_Formalism_NormUnitaryCountingLemmas_NU_rep


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField
open scoped ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RowForm Formalism.L2.SG.Pf.RowForm.RealDecompL
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting.HidaSetting D) (u u' : D.what₂.Word)
  {what₂ rows' : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
namespace Formalism.L2.SG.Pf.RowForm.RealDecompL
theorem _root_.solution (t : TermOp.GTerm X u u' (X.Fu u) (X.Fu u') what₂ rows') (w : Point D.host.E (D.R.rS + 1))
    (hw : t.toTerm.atPt w) : IsInCell (ZhatOM (ZhatL (lf D (X.Fu u)) t.frame)) w := by
  obtain ⟨F', hrep, -, hc⟩ := hw
  have hmk : TermDef.Rep t.lam (lf D (X.Fu u)) (TermDef.PD D t.lam (lf D (X.Fu u)) u') t.toTerm.cls t.frame :=
    TermDef.rep_mk ⟨t.frame, t.rep.2.2.2.2⟩
  exact (Pf.cell_rep_iff (Pf.cell_function_holds _ _ _) hrep hmk w).1 hc
end Formalism.L2.SG.Pf.RowForm.RealDecompL
