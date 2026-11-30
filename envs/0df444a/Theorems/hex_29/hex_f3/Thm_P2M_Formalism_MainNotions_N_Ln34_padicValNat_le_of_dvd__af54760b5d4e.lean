-- Prove2me | Theorems.hex_29.hex_f3.Thm_P2M_Formalism_MainNotions_N_Ln34_padicValNat_le_of_dvd__af54760b5d4e
-- name    : P2M_Formalism_MainNotions_N_Ln34_padicValNat_le_of_dvd__af54760b5d4e
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:04:40.228372+00:00
-- url     : https://prove2.me/theorems/29f3881d-43aa-5b29-99b7-93208f3e5a0f
-- title:
--   P2 M Formalism Main Notions N Ln34 padic Val Nat le of dvd  af54760b5d4e: P2 M Formalism Main Notions N Ln34 padic Val Nat le of dvd  af54760b5d4e
-- statement:
--   The P2 M Formalism Main Notions N Ln34 padic Val Nat le of dvd  af54760b5d4e construction uses the P2 M Formalism Main Notions N Ln34 padic Val Nat le of dvd  af54760b5d4e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/LiftPf.lean#L9-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/LiftPf.lean#L9-L22

import Definitions.hex_3f.hex_ab.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_LiftPfB
import Definitions.hex_e6.hex_41.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_LiftPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules Formalism.MainNotions.N.Ln34.CyclotomicLifting

theorem P2M_Formalism_MainNotions_N_Ln34_padicValNat_le_of_dvd__af54760b5d4e (p : ℕ) {a b : ℕ} (hab : a ∣ b) (hb : b ≠ 0) :
    padicValNat p a ≤ padicValNat p b := by sorry

alias «Formalism».«MainNotions».«N».«Ln34».«padicValNat_le_of_dvd'» := P2M_Formalism_MainNotions_N_Ln34_padicValNat_le_of_dvd__af54760b5d4e
