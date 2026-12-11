-- Prove2me | Theorems.hex_32.hex_b8.Thm_P2M_Formalism_MainNotions_PairMembershipBlocks_plMul__a5b56a010472
-- name    : P2M_Formalism_MainNotions_PairMembershipBlocks_plMul__a5b56a010472
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T09:35:36.442037+00:00
-- url     : https://prove2.me/theorems/32b84dfc-f2d0-5b89-8b38-49f3005bd6db
-- title:
--   P2 M Formalism Main Notions Pair Membership Blocks pl Mul  a5b56a010472: P2 M Formalism Main Notions Pair Membership Blocks pl Mul  a5b56a010472
-- statement:
--   The P2 M Formalism Main Notions Pair Membership Blocks pl Mul  a5b56a010472 construction uses the P2 M Formalism Main Notions Pair Membership Blocks pl Mul  a5b56a010472 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/XXgZeroP.lean#L86-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/XXgZeroP.lean#L86-L116

import Definitions.hex_03.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_TouchCOfMem
import Definitions.hex_20.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_XXgZeroP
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
open Formalism Formalism.MainNotions Formalism.MainNotions.PairMembershipBlocks
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.TestSideWords.TwistedFiltration.G2
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {r J : ℕ} [NeZero J]
  [NeZero r] (Dt : SignedChainData p O r J)

theorem P2M_Formalism_MainNotions_PairMembershipBlocks_plMul__a5b56a010472 (x0 : TL J Dt.nL r) (a : Fin r) (d d' : TL J Dt.nL r → ℕ) (h0 : d x0 = d' x0 + 1)
    (h1 : ∀ i, i ≠ x0 → d' i = d i) (th th' : ∀ j, Fin (Dt.nch j) → ℝ) (thL thL' : ZMod J → Fin r → ℝ)
    (t1 : ∀ j i, th j i ≤ th' j i)
    (t2 : ∀ j i, touchC Dt x0 j i → Dt.trueLet.vec x0 = false → th j i + 1 ≤ th' j i)
    (t3 : ∀ j m, thL j m ≤ thL' j m)
    (t4 : ∀ j m, x0 ∈ Dt.TSet j m → Dt.trueLet.vec x0 = false → thL j m + 1 ≤ thL' j m)
    (H : MvPolynomial (TL J Dt.nL r × Fin r) (KK O)) (hH : XXg Dt d' th' thL' H) :
    XXg Dt d th thL (X (x0, a) * H) := by sorry

alias «Formalism».«MainNotions».«PairMembershipBlocks».«plMul'» := P2M_Formalism_MainNotions_PairMembershipBlocks_plMul__a5b56a010472
