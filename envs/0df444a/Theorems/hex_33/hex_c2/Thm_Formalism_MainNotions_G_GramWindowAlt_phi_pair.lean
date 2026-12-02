-- Prove2me | Theorems.hex_33.hex_c2.Thm_Formalism_MainNotions_G_GramWindowAlt_phi_pair
-- name    : Formalism.MainNotions.G.GramWindowAlt.phi_pair
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T12:15:58.304595+00:00
-- url     : https://prove2.me/theorems/33c2274a-a249-5682-848e-5f8e73ffce14
-- title:
--   Gram Window Alt: phi pair
-- statement:
--   The Gram Window Alt construction uses the phi pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FockGramWindow/PhiPair.lean#L18-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FockGramWindow/PhiPair.lean#L18-L46

import Definitions.hex_38.hex_0c.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_GramWindow2
import Definitions.hex_13.hex_07.Def_Formalism_ThetaLogCoordinates_BihomogeneousPairs_LetterChainEmbeddings_TieFPowMulFree
import Definitions.hex_2b.hex_96.Def_Formalism_PolynomialDimension_ChangeLatticeGoodRank
import Definitions.hex_a5.hex_cb.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_PhiPair
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GramWindowAlt
open MvPolynomial Finset Formalism.GM
variable {p : ℕ} [Fact p.Prime] {σ : Type} {r : ℕ} (w e : Fin r → σ)

theorem Formalism.MainNotions.G.GramWindowAlt.phi_pair (hw : Function.Injective w) (he : Function.Injective e) (hwe : ∀ c d, w c ≠ e d) (hr : 1 ≤ r)
    (o n z : ℕ) (u v : MvPolynomial σ ℚ_[p]) (hv : BiHom w e o n v) :
    ((o + n + r + z - 1).choose (min o n) : ℚ_[p]) * M.fockK (tiePhi w e o n z u) v =
      ∑ l ∈ range (min o n + 1), (-1 : ℚ_[p]) ^ l * ((o + n + r + z - 1 - l).choose (min o n - l) : ℚ_[p]) *
        mX w e (min o n) l u v := by sorry
