-- Prove2me | Theorems.hex_46.hex_6e.Thm_Formalism_MainNotions_LetterSubstitution_XXg_sum
-- name    : Formalism.MainNotions.LetterSubstitution.XXg_sum
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T04:50:53.350901+00:00
-- url     : https://prove2.me/theorems/466eed1e-882d-5318-bf1d-33ab960539fb
-- title:
--   Letter Substitution: XXg sum
-- statement:
--   The Letter Substitution construction uses the XXg sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialSupport/SupportSubNuSet.lean#L212-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialSupport/SupportSubNuSet.lean#L212-L219

import Definitions.hex_aa.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_NoOpStep
import Definitions.hex_fd.hex_c0.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_TwistedMonomialFiltration_MaxTwistDegreePderivLeAddOne
import Definitions.hex_bd.hex_8a.Def_Formalism_SharpRestriction_GrowthBounds_MonomialSupport_SupportSubNuSet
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
open Formalism Formalism.MainNotions Formalism.MainNotions.LetterSubstitution
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.PairMembershipBlocks
variable {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {r J : ℕ} [NeZero J] [NeZero r]
  (Dt : SignedChainData p O r J) (d : TL J Dt.nL r → ℕ) (th : ∀ j, Fin (Dt.nch j) → ℝ) (thL : ZMod J → Fin r → ℝ)

theorem Formalism.MainNotions.LetterSubstitution.XXg_sum {κ : Type} (S : Finset κ) (f : κ → MvPolynomial (TL J Dt.nL r × Fin r) (KK O))
    (h : ∀ k ∈ S, XXg Dt d th thL (f k)) : XXg Dt d th thL (∑ k ∈ S, f k) := by sorry
