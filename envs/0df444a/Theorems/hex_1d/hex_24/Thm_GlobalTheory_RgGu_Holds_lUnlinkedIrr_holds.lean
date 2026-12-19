-- Prove2me | Theorems.hex_1d.hex_24.Thm_GlobalTheory_RgGu_Holds_lUnlinkedIrr_holds
-- name    : GlobalTheory.RgGu.Holds.lUnlinkedIrr_holds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-19T00:39:30.699853+00:00
-- url     : https://prove2.me/theorems/1d24ef2f-2cd4-5e9a-bd6c-108151cebb44
-- title:
--   Holds: l Unlinked Irr holds
-- statement:
--   The Holds construction uses the l Unlinked Irr holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GenericUnitaryGL/GenericUnitaryDualGLOfTwo.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GenericUnitaryGL/GenericUnitaryDualGLOfTwo.lean#L17-L19

import Mathlib
import Definitions.hex_82.hex_ec.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_GenericUnlinkedGL_GenericUnlinkedGLOfSegRep2
import Definitions.hex_1d.hex_0e.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_UnlinkedIrreducibility_LUnlinkedCommPole
import Definitions.hex_48.hex_3c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__SquareIntegrableSegment_bbefeb6d10c2f3c2
import Definitions.hex_4d.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpehLanglandsQuotient
import Definitions.hex_b8.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SegmentLinkedShift
import Definitions.hex_99.hex_60.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_GenericUnlinkedGLOfExhaustion
import Definitions.hex_8c.hex_5f.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_SegmentJacquetSubquotients_SegmentRepresentation
import Definitions.hex_55.hex_5d.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_GenericUnitaryDualGLOfTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RgGu GlobalTheory.RgGu.Holds

theorem GlobalTheory.RgGu.Holds.lUnlinkedIrr_holds :
    ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k], GlobalTheory.BZSeg.LUnlinkedIrr k := by sorry
