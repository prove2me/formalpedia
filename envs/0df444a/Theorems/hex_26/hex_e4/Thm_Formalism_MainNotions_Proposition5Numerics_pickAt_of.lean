-- Prove2me | Theorems.hex_26.hex_e4.Thm_Formalism_MainNotions_Proposition5Numerics_pickAt_of
-- name    : Formalism.MainNotions.Proposition5Numerics.pickAt_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T21:59:09.402368+00:00
-- url     : https://prove2.me/theorems/26e47fcc-6410-56d8-a051-893ad6c7c4de
-- title:
--   Proposition5 Numerics: pick At of
-- statement:
--   The Proposition5 Numerics construction uses the pick At of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/GramExponentArithmetic.lean#L133-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/GramExponentArithmetic.lean#L133-L193

import Definitions.hex_37.hex_55.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PickCore
import Definitions.hex_b4.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_Imports
import Definitions.hex_99.hex_59.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_BinomCombFOnFinset
import Definitions.hex_76.hex_56.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_VBBMonomialOne
import Definitions.hex_79.hex_55.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_SizeStep
import Definitions.hex_90.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_JointEIntList
import Definitions.hex_2e.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_GramExponentArithmetic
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
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.G.GLWeightTheory

theorem Formalism.MainNotions.Proposition5Numerics.pickAt_of (p : ℕ) [hpF : Fact p.Prime] {n' r K m : ℕ} [NeZero n'] [NeZero r] [NeZero K] (O : Type) [CommRing O]
    [IsDomain O] [IsDiscreteValuationRing O] (S : UniformizedDVR p O) (w : O) (hw2 : w ^ 2 = (p : O)) (hwi : Irreducible w)
    (hk : m + 1 = r + K) (Fr : Frames n' r) [NeZero Fr.J] (deg : Fin n' → ℕ) (Y : ℝ) (N₁ G' cP : ℕ) (hcP : 1 ≤ cP)
    (d : Fin n' → ℕ) (Dn : ℝ)
    (hB : ∀ (j : ZMod Fr.J) (u : ℕ), u < segmentLetterCount Fr j + r →
      3 / 8 * slU Fr p deg Y (r + K) (segmentLetterCount Fr) j u < Bo p Fr deg (segZ j) (posU Fr (segmentLetterCount Fr j) (segZ j) u) / 2)
    (hDig : DigFacts Fr p O hk (segmentLetterCount Fr) d)
    (hJP : ∀ Dt : SignedChainData p O r Fr.J, JPAt (K := K) p O Dt)
    (hNo : ∀ Dt : SignedChainData p O r Fr.J, NoAt (K := K) p O Fr cP Dt)
    (hGa : GaAt (K := K) p O Fr (segmentLetterCount Fr))
    (hSz : SizeAt (K := K) p Fr (segmentLetterCount Fr) d Dn)
    (G : MvPolynomial (TV n' (m + 1)) (KK O)) (hdeg : HasMultideg G d) (h0 : InWj w G 0) (h1 : ¬ InWj w G 1)
    (hMem : MemAt p O hk Fr deg Y N₁ G' cP G) :
    PickAt p O hk Fr deg Y N₁ G' cP d (kapFl p (m + 1) d) Dn G := by sorry
