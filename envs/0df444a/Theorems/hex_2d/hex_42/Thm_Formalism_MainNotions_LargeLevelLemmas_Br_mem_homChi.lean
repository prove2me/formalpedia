-- Prove2me | Theorems.hex_2d.hex_42.Thm_Formalism_MainNotions_LargeLevelLemmas_Br_mem_homChi
-- name    : Formalism.MainNotions.LargeLevelLemmas.Br.mem_homChi
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T03:53:44.348498+00:00
-- url     : https://prove2.me/theorems/2d429f5f-72f9-575f-852c-59ee28f64e61
-- title:
--   Br: mem hom Chi
-- statement:
--   The Br construction uses the mem hom Chi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SecondPropositionEveryLocalisation.lean#L569-L573
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SecondPropositionEveryLocalisation.lean#L569-L573

import Definitions.hex_77.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_LargeLevelLemmas
import Definitions.hex_c5.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_EndomorphismIndexBound
import Definitions.hex_26.hex_3a.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_LemmaDetPoly
import Definitions.hex_7f.hex_1c.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_BridgeDet
import Definitions.hex_82.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondPropositionEveryLocalisation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.LargeLevelLemmas
open Formalism.MainNotions.LargeLevelLemmas.Br
open Formalism.NG Matrix Module Kronecker
open Formalism.MainNotions.N
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) {i : N.Loc}
variable (r : N.X i → (GE N →* GL (Fin R.nV) (N.O i)))
  (ρ : N.X i → (GE N →* GL (Fin R.r) (N.O i))) (π : N.X i) (S : IdempotentChoiceData N i)

theorem Formalism.MainNotions.LargeLevelLemmas.Br.mem_homChi {g : ℕ} (Rel : Set (Fin g → S.X' → MatN N i)) (c : Fin R.t)
    (w : Fin g → KmodO (N.O i)) :
    w ∈ homChi N S Rel c ↔ ∀ θ ∈ Rel, ∑ j, S.ψχ c (θ j) • w j = 0 := by sorry
