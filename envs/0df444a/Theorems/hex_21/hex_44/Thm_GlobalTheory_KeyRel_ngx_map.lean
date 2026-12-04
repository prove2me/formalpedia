-- Prove2me | Theorems.hex_21.hex_44.Thm_GlobalTheory_KeyRel_ngx_map
-- name    : GlobalTheory.KeyRel.ngx_map
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T03:34:08.67451+00:00
-- url     : https://prove2.me/theorems/2144b327-80d7-5c44-97fe-b59d2902d9f9
-- title:
--   Key Rel: ngx map
-- statement:
--   The Key Rel construction uses the ngx map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SameRowDoubleCosetInnerDataOneRationalClass.lean#L246-L269
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SameRowDoubleCosetInnerDataOneRationalClass.lean#L246-L269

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

theorem GlobalTheory.KeyRel.ngx_map (K : GV D) {T1 T2 T3 T4 : D.host.E}
    (P : LFlag (VS D) D.R.rS T1) (P' : LFlag (VS D) D.R.rS T2) (Q : LFlag (VS D) D.R.rS T3) (Q' : LFlag (VS D) D.R.rS T4)
    (h1 : (Xsp P).map (K : (VS D).V →ₗ[D.host.E] (VS D).V) = Xsp Q)
    (h2 : (Xsp P').map (K : (VS D).V →ₗ[D.host.E] (VS D).V) = Xsp Q') (Λ : LV D) (g : ℕ) (y : (VS D).V) :
    K y ∈ NgX (Formalism.HermitianLatticesTheory.gmap K Λ) g Q Q' ↔ y ∈ NgX Λ g P P' := by sorry
