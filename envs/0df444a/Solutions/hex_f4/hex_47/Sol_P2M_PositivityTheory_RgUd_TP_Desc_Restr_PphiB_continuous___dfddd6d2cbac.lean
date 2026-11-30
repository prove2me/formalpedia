-- Prove2me | solution 1 for P2M_PositivityTheory_RgUd_TP_Desc_Restr_PphiB_continuous___dfddd6d2cbac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:00:51.898133+00:00
-- url     : https://prove2.me/submissions/c7c8b3ff-b69f-4e03-b2fc-7acf736035ca

import Definitions.hex_c2.hex_51.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_RestrictedCharpolys_FbExists
import Definitions.hex_4a.hex_9e.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_RestrictedCharpolys_ContinuousEF
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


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
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Desc PositivityTheory.RgUd.TP.Desc.Restr PositivityTheory.RgUd.TP.Desc.Restr.PphiB
open PositivityTheory.RgUd.TP.Desc.Restr PositivityTheory.RgUd.TP.Desc.Restr.PphiA
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {p c d : ℕ} [Fact p.Prime] [CharP k p] (B : FB k (p ^ c) d) {n : ℕ}
namespace PositivityTheory.RgUd.TP.Desc.Restr.PphiB
theorem _root_.solution : Continuous (φ B (n := n)) := by
  show Continuous (φM B)
  unfold φM
  refine continuous_pi fun r => continuous_pi fun s => ?_
  have hx : Continuous fun a : Matrix (Fin n) (Fin n) k => a (ix r).1 (ix s).1 * B.β (ix s).2 := by
    fun_prop
  exact (continuous_apply _).comp (B.cont.comp hx)
end PositivityTheory.RgUd.TP.Desc.Restr.PphiB
