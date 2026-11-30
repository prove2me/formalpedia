-- Prove2me | solution 1 for GlobalTheory.BZSeg.Cusp.nontrivial_of_isIrreducible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:35:13.805244+00:00
-- url     : https://prove2.me/submissions/60de2088-7fc8-4aaf-840c-808f2dfadad9

import Mathlib
import Definitions.hex_79.hex_6d.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_SegmentCuspLines_ProdIrrFiniteLength
import Definitions.hex_9b.hex_7e.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_CuspidalGenericity_Direct
import Definitions.hex_32.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NontrivialTwJacquetOfSurjective
import Definitions.hex_bc.hex_70.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_CuspidalGenericity_Bridge

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir
open GlobalTheory GlobalTheory.BZSeg GlobalTheory.BZSeg.Cusp
namespace GlobalTheory.BZSeg.Cusp
theorem _root_.solution {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (h : ρ.IsIrreducible) : Nontrivial V := by
  by_contra hV
  rw [not_nontrivial_iff_subsingleton] at hV
  exact bot_ne_top (α := Subrepresentation ρ) (Subrepresentation.ext (Subsingleton.elim _ _))
end GlobalTheory.BZSeg.Cusp
