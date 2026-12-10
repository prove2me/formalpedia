-- Prove2me | Theorems.hex_1c.hex_3d.Thm_Formalism_MainNotions_Proposition5Numerics_levImg_coeff
-- name    : Formalism.MainNotions.Proposition5Numerics.levImg_coeff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T11:26:32.797321+00:00
-- url     : https://prove2.me/theorems/1c3d9e77-e8c9-51e9-9ab8-a5ab235cb967
-- title:
--   Proposition5 Numerics: lev Img coeff
-- statement:
--   The Proposition5 Numerics construction uses the lev Img coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/LevImgCoeffBigM.lean#L51-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/LevImgCoeffBigM.lean#L51-L59

import Definitions.hex_ec.hex_d2.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_NoMonMultideg
import Definitions.hex_3f.hex_8c.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_LevImgCoeffBigM
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
variable {n' r K m : ℕ} [NeZero n'] (Fr : Frames n' r) (p : ℕ) (O : Type) [CommRing O] [IsDomain O]
  (hk : m + 1 = r + K) {J : ℕ} [NeZero J] (nL : ZMod J → ℕ)

theorem Formalism.MainNotions.Proposition5Numerics.levImg_coeff (rho : TL J nL r × Fin (r + K) → ℕ) (dPl dNo : TL J nL r → ℕ)
    (G : MvPolynomial (TV n' (m + 1)) (KK O)) (bp : TL J nL r × Fin r →₀ ℕ) (bn : TL J nL r × Fin K →₀ ℕ) :
    ((levImg Fr p hk nL rho dPl dNo G).coeff bp).coeff bn =
      ∑ mo ∈ G.support.filter (fun mo => InLow Fr p hk nL rho mo ∧ InBlock Fr p hk nL dPl dNo mo),
        if plMon Fr p hk nL mo = bp ∧ noMon Fr p hk nL mo = bn then G.coeff mo else 0 := by sorry
