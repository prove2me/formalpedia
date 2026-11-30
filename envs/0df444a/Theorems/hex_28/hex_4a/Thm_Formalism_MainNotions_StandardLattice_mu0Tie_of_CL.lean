-- Prove2me | Theorems.hex_28.hex_4a.Thm_Formalism_MainNotions_StandardLattice_mu0Tie_of_CL
-- name    : Formalism.MainNotions.StandardLattice.mu0Tie_of_CL
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:48:20.688289+00:00
-- url     : https://prove2.me/theorems/284a2ee2-a5a6-5ae4-a742-7e45cb8fed33
-- title:
--   Standard Lattice: mu0 Tie of CL
-- statement:
--   The Standard Lattice construction uses the mu0 Tie of CL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/AdmittedWeylDimension.lean#L104-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/AdmittedWeylDimension.lean#L104-L106

import Definitions.hex_01.hex_c5.Def_Formalism_SharpRestriction_GlobalSchurBounds_TheoremThreeOfExplicitAndCompact
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_d2.hex_ec.Def_Formalism_SharpRestriction_GlobalSchurBounds_AdmittedWeylDimension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.StandardLattice
open NumberField Formalism.BasicNotions Finset Formalism.MainNotions.S
open scoped TensorProduct
attribute [instance] ColRep.nacg ColRep.ips

theorem Formalism.MainNotions.StandardLattice.mu0Tie_of_CL (D : D7) (Lv : LevelData D) (h : LevelDataRankBound D Lv) (hW : AdmittedWeylDimension D) (u : D.what₂.Word)
    (hs : TrivStab D Lv u) (X : ColRep D Lv u) (hX : BaseWeightColumnCondition D Lv u X) : Mu0Tie D u := by sorry
