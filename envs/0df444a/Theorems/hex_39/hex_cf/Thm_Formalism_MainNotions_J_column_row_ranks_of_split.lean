-- Prove2me | Theorems.hex_39.hex_cf.Thm_Formalism_MainNotions_J_column_row_ranks_of_split
-- name    : Formalism.MainNotions.J.column_row_ranks_of_split
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:01:58.918941+00:00
-- url     : https://prove2.me/theorems/39cffb98-3730-5833-8892-d56b248b8215
-- title:
--   J: column row ranks of split
-- statement:
--   The J construction uses the column row ranks of split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/SfromGLx.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/SfromGLx.lean#L17-L20

import Definitions.hex_7a.hex_1a.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLu
import Definitions.hex_2a.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker
import Definitions.hex_51.hex_b9.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLx
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open NumberField Formalism.BasicNotions

theorem Formalism.MainNotions.J.column_row_ranks_of_split (D : D7) (Lv : LevelData D) (h4 : StandardLattice.Conclusion4f D Lv) (h2 : StandardLattice.VolumeEqMass₂ D)
    (hD : StandardLattice.FactDstar D) (hG : StandardLattice.GBig D) (hT : ∀ u, S.SplitsE D (D.mem u).A.T) (hM : ∀ u, StandardLattice.Mu0Tie D u) :
    LocalBesselAndTopKernel.FamilyMidVolume D := by sorry
