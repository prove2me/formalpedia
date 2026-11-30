-- Prove2me | Theorems.hex_1b.hex_7c.Thm_Formalism_MainNotions_Gaps_SizeBoundsAlt_gp_Cf_prod_pow_mul
-- name    : Formalism.MainNotions.Gaps.SizeBoundsAlt.gp_Cf_prod_pow_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:08:43.420786+00:00
-- url     : https://prove2.me/theorems/1b7ca068-52ae-47cb-a37c-4e6e877ebe08
-- title:
--   Size Bounds Alt: gp Cf prod pow mul
-- statement:
--   The Size Bounds Alt construction uses the gp Cf prod pow mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LogSupSumLeOfNonvanishingDetLimit.lean#L1736-L1748
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LogSupSumLeOfNonvanishingDetLimit.lean#L1736-L1748

import Mathlib
import Definitions.hex_60.hex_bb.Def_Formalism_LocalRingCardinality_DataArith
import Definitions.hex_b5.hex_8b.Def_Formalism_FilteredPoleLength_LocalDescentLevels_InvFromBlocksApplyZero
import Definitions.hex_b9.hex_08.Def_Formalism_PeriodIntegrals_Transference
import Definitions.hex_fa.hex_54.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TransferenceMinima
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_1f.hex_5c.Def_Formalism_LogFactorialIndices_SignedSubspaceIndex_IdxBase
import Definitions.hex_51.hex_a1.Def_Formalism_LogFactorialIndices_SignedSubspaceIndex_IdxDet
import Definitions.hex_cc.hex_69.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PairedCharacterCondition
import Definitions.hex_be.hex_9d.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LogSupSumLeOfNonvanishingDetLimit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Module Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.SizeBoundsAlt
variable {R : Type} [CommRing R] {ι : Type} {W : Type} {G : W → Type} [∀ w, AddCommGroup (G w)]
  (inc : ∀ w, G w →+ R) (Pr : ∀ w, G w → Prop)
variable {inc Pr}

theorem Formalism.MainNotions.Gaps.SizeBoundsAlt.gp_Cf_prod_pow_mul (p0 : ∀ w, Pr w 0) (padd : ∀ w x y, Pr w x → Pr w y → Pr w (x + y))
    {add : W → W → W}
    (pmul : ∀ w w' (F : G w) (F' : G w'), Pr w F → Pr w' F' →
      ∃ H : G (add w w'), inc _ H = inc w F * inc w' F' ∧ Pr _ H)
    {wL w : W} {I : Type} (T : Finset I) (s : I → MvPolynomial ι R) (hs : ∀ i, Cf inc Pr wL (s i))
    {q : MvPolynomial ι R} (hq : Cf inc Pr w q) (al : I → ℕ) :
    Cf inc Pr (wtIter add wL w (∑ i ∈ T, al i)) ((∏ i ∈ T, s i ^ al i) * q) := by sorry
