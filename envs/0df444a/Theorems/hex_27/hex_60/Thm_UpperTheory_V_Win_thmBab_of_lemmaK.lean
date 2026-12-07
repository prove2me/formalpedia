-- Prove2me | Theorems.hex_27.hex_60.Thm_UpperTheory_V_Win_thmBab_of_lemmaK
-- name    : UpperTheory.V.Win.thmBab_of_lemmaK
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:17:48.882196+00:00
-- url     : https://prove2.me/theorems/2760a55d-1e26-597d-9928-3ad8138b0210
-- title:
--   Win: thm Bab of lemma K
-- statement:
--   The Win construction uses the thm Bab of lemma K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LayeredIsomorphisms/ThmBabOfLemmaK.lean#L9-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LayeredIsomorphisms/ThmBabOfLemmaK.lean#L9-L12

import Definitions.hex_cb.hex_8f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LayeredIsomorphisms_ThmBabOf
import Definitions.hex_90.hex_e5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_IsAlgClosureRat
import Definitions.hex_b0.hex_21.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AdditiveValuationNorms_ABoundOfIsTower
import Definitions.hex_61.hex_4d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LayeredIsomorphisms_ThmBabOfLemmaK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.GaloisCohomology
open UpperTheory UpperTheory.V UpperTheory.V.Win

theorem UpperTheory.V.Win.thmBab_of_lemmaK (hP : GlobalTheory.Published.PoitouTateDuality) (hF : LocalFinitenessK) (hT : LocalTateDualityK)
    (hFW : Published.FerreroWashington) (hK : ∃ CK : ℝ, LemmaK CK) : ∃ K : BConst, ∀ Ct : ℝ, 1 ≤ Ct → ThmBab K Ct := by sorry
