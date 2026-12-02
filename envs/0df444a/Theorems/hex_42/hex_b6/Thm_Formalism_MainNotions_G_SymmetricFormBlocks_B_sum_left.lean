-- Prove2me | Theorems.hex_42.hex_b6.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_B_sum_left
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.B_sum_left
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T12:20:29.199158+00:00
-- url     : https://prove2.me/theorems/42b651f3-f639-580d-adea-e47241fe232c
-- title:
--   Symmetric Form Blocks: B sum left
-- statement:
--   The Symmetric Form Blocks construction uses the B sum left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/GoodLeSmallMat.lean#L17-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/GoodLeSmallMat.lean#L17-L27

import Definitions.hex_07.hex_ac.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_OrthCountOf
import Definitions.hex_fc.hex_9f.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_GoodCountMem
import Definitions.hex_1e.hex_97.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_GoodLeSmallMat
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

theorem Formalism.MainNotions.G.SymmetricFormBlocks.B_sum_left {p : ℕ} [Fact p.Prime] {σ ι : Type} (B : MvPolynomial σ ℚ_[p] → MvPolynomial σ ℚ_[p] → ℚ_[p])
    (hsm : ∀ (c : ℚ_[p]) u v, B (c • u) v = c * B u v) (hadd : ∀ u u' v, B (u + u') v = B u v + B u' v)
    (s : Finset ι) (g : ι → MvPolynomial σ ℚ_[p]) (v : MvPolynomial σ ℚ_[p]) :
    B (∑ i ∈ s, g i) v = ∑ i ∈ s, B (g i) v := by sorry
