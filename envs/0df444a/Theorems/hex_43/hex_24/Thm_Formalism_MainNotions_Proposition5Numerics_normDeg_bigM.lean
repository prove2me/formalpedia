-- Prove2me | Theorems.hex_43.hex_24.Thm_Formalism_MainNotions_Proposition5Numerics_normDeg_bigM
-- name    : Formalism.MainNotions.Proposition5Numerics.normDeg_bigM
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:20:12.521017+00:00
-- url     : https://prove2.me/theorems/4324d939-07c4-590f-af22-6fefbf106676
-- title:
--   Proposition5 Numerics: norm Deg big M
-- statement:
--   The Proposition5 Numerics construction uses the norm Deg big M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/MembDegF.lean#L32-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/MembDegF.lean#L32-L90

import Definitions.hex_c2.hex_d8.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_HomCompRename
import Definitions.hex_fc.hex_70.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembDegF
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
open Formalism.MainNotions.G.WittFrameLocaliserOrders Formalism.MainNotions.G.symbolGeneratorData
variable {n' r K m : ℕ} [NeZero n'] (Fr : Frames n' r) (p : ℕ) (hk : m + 1 = r + K) {J : ℕ} [NeZero J]
  (nL : ZMod J → ℕ)

theorem Formalism.MainNotions.Proposition5Numerics.normDeg_bigM (hinj : Function.Injective fun x : TL J nL r => posOf n' (posTL Fr x))
    (htop : ∀ x : TL J nL r, posOf n' (posTL Fr x) ∈ Fr.TT)
    (rho : TL J nL r × Fin (r + K) → ℕ) (dPl dNo : TL J nL r → ℕ)
    (bp : TL J nL r × Fin r →₀ ℕ) (bn : TL J nL r × Fin K →₀ ℕ) (h1 : ∀ x, multideg bp x = dPl x)
    (h2 : ∀ x, multideg bn x = dNo x) (mm : TV n' (r + K) →₀ ℕ)
    (hmm : ∀ v, mm v = bigM Fr p hk nL rho bp bn (castVK hk v)) :
    normDeg r mm = oOf Fr p nL rho dPl dNo := by sorry
