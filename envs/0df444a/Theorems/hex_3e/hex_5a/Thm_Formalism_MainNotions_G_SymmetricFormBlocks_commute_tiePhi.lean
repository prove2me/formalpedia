-- Prove2me | Theorems.hex_3e.hex_5a.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_commute_tiePhi
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.commute_tiePhi
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T12:19:09.762854+00:00
-- url     : https://prove2.me/theorems/3e5add09-a6e9-51a4-a79d-d1a00b9415c9
-- title:
--   Symmetric Form Blocks: commute tie Phi
-- statement:
--   The Symmetric Form Blocks construction uses the commute tie Phi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/CommuteEPderiv.lean#L62-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/CommuteEPderiv.lean#L62-L76

import Definitions.hex_31.hex_81.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_PhisBSelfAdj
import Definitions.hex_62.hex_ff.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_PhiInt
import Definitions.hex_e3.hex_9d.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_CommuteEPderiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Finset
variable {p : ℕ} [Fact p.Prime] {σ : Type} {r : ℕ}

theorem Formalism.MainNotions.G.SymmetricFormBlocks.commute_tiePhi (w e w' e' : Fin r → σ) (h1 : ∀ c c', w c ≠ w' c') (h2 : ∀ c c', e c ≠ w' c')
    (h3 : ∀ c c', w c ≠ e' c') (h4 : ∀ c c', e c ≠ e' c') (o n z o' n' z' : ℕ) (x : MvPolynomial σ ℚ_[p]) :
    Formalism.GM.tiePhi w e o n z (Formalism.GM.tiePhi w' e' o' n' z' x) = Formalism.GM.tiePhi w' e' o' n' z' (Formalism.GM.tiePhi w e o n z x) := by sorry
