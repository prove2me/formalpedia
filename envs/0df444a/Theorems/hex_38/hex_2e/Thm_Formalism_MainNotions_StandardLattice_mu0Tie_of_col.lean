-- Prove2me | Theorems.hex_38.hex_2e.Thm_Formalism_MainNotions_StandardLattice_mu0Tie_of_col
-- name    : Formalism.MainNotions.StandardLattice.mu0Tie_of_col
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:48:48.466329+00:00
-- url     : https://prove2.me/theorems/382ed0fb-86d9-53de-b082-4241d8191c21
-- title:
--   Standard Lattice: mu0 Tie of col
-- statement:
--   The Standard Lattice construction uses the mu0 Tie of col property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/CountHypothesesIffText.lean#L110-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/CountHypothesesIffText.lean#L110-L112

import Definitions.hex_d2.hex_ec.Def_Formalism_SharpRestriction_GlobalSchurBounds_AdmittedWeylDimension
import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Definitions.hex_8c.hex_77.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_CountHypothesesIffText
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

theorem Formalism.MainNotions.StandardLattice.mu0Tie_of_col (D : D7) (Lv : LevelData D) (h17 : adm17 D Lv) (hp : Conclusion4p D Lv) (hg : GBig D)
    (hW : AdmittedWeylDimension D) (u : D.what₂.Word) (X : ColRep D Lv u) (hX : BaseWeightColumnCondition D Lv u X) : Mu0Tie D u := by sorry
