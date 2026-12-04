-- Prove2me | Theorems.hex_44.hex_72.Thm_GlobalTheory_KeyRel_gdat_eq_of_corr
-- name    : GlobalTheory.KeyRel.gdat_eq_of_corr
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T03:30:48.753565+00:00
-- url     : https://prove2.me/theorems/44729d1b-cbed-5844-8a0a-cb17217b8be4
-- title:
--   Key Rel: gdat eq of corr
-- statement:
--   The Key Rel construction uses the gdat eq of corr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SameRowDoubleCosetInnerDataOneRationalClass.lean#L216-L244
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SameRowDoubleCosetInnerDataOneRationalClass.lean#L216-L244

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_b6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniqueIsometryFixingBothFramesOfFrameAdaptStatement
import Definitions.hex_1e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermRowDoubleCosetEqIffIsometriesStatement
import Definitions.hex_5d.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SameRowDoubleCosetInnerDataOneRationalClass
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.KeyRel
variable {D : D7}

theorem GlobalTheory.KeyRel.gdat_eq_of_corr {T T' : D.host.E} (F : LFlag (VS D) D.R.rS T) (F' : LFlag (VS D) D.R.rS T') (M N : LV D)
    (h1 : ∀ x ∈ Lrep M F, ∃ y ∈ Lrep N F, x - y ∈ Xsp F)
    (h2 : ∀ y ∈ Lrep N F, ∃ x ∈ Lrep M F, x - y ∈ Xsp F)
    (h3 : ∀ x ∈ Lrep M F', ∃ y ∈ Lrep N F', x - y ∈ Xsp F')
    (h4 : ∀ y ∈ Lrep N F', ∃ x ∈ Lrep M F', x - y ∈ Xsp F')
    (h5 : ∀ l ∈ Lrep M F, ∀ l' ∈ Lrep M F', l - l' ∈ NgX M (gS D) F F' →
      ∃ m ∈ Lrep N F, ∃ m' ∈ Lrep N F', l - m ∈ Xsp F ∧ l' - m' ∈ Xsp F' ∧ m - m' ∈ NgX N (gS D) F F')
    (h6 : ∀ m ∈ Lrep N F, ∀ m' ∈ Lrep N F', m - m' ∈ NgX N (gS D) F F' →
      ∃ l ∈ Lrep M F, ∃ l' ∈ Lrep M F', l - m ∈ Xsp F ∧ l' - m' ∈ Xsp F' ∧ l - l' ∈ NgX M (gS D) F F') :
    gdat F F' M = gdat F F' N := by sorry
