-- Prove2me | Theorems.hex_13.hex_c3.Thm_Formalism_MainNotions_TestSideCounting_one_sided_lemma4_realisable
-- name    : Formalism.MainNotions.TestSideCounting.one_sided_lemma4_realisable
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T15:05:42.77918+00:00
-- url     : https://prove2.me/theorems/13c35ed1-cf99-57f9-a214-7f74634f10e2
-- title:
--   Test Side Counting: one sided lemma4 realisable
-- statement:
--   The Test Side Counting construction uses the one sided lemma4 realisable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/OneSidedLemma4Realisable.lean#L33-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/OneSidedLemma4Realisable.lean#L33-L49

import Definitions.hex_a5.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_TestSideExplicitIdentification
import Definitions.hex_a4.hex_cb.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_OneSidedLemma4OfAdmittedTheoremII
import Definitions.hex_84.hex_54.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_OneSidedLemma4Realisable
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
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14
open Formalism.L2.G.Model (kapR)

theorem Formalism.MainNotions.TestSideCounting.one_sided_lemma4_realisable (D : Formalism.BasicNotions.D7) (CLa CD Csz : ℝ) (h6 : OneSidedLemma4 D CLa CD Csz) {p n' r K : ℕ} [Fact p.Prime] [NeZero n']
    [NeZero r] [NeZero K] (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra (WF p n') O]
    (S : UniformizedDVR p O) (hO : OHyp p n' O S) {k : ℕ} (hk : k = r + K) (hH : CommonHypotheses p n' r k) (Fr : Frames n' r)
    (L₁ N₁ G' : ℕ) (hV : Fr.Valid L₁ N₁) (hT : TwistBound p Fr (p ^ G')) (deg : Fin n' → ℕ) (a : ℕ) (Y : ℝ)
    (c0 c'' cStar : ℕ) (Dd : ℝ) (hII : HypII CLa CD Csz p Fr k L₁ N₁ G' deg a Y c0 c'' cStar Dd)
    (g : Matrix (Fin k) (Fin k) (WF p n')) (hg : IsGLW g) (o : ℕ) (sig : MvPolynomial (TV n' k) (KK O))
    (hs : OneSidedLemma4Element p K O Fr N₁ G' (cPrime n' r Fr.TT.card c0 c'' cStar) deg Y hk o sig) :
    Realisable p n' S.w n' r g (cPrime n' r Fr.TT.card c0 c'' cStar) o sig := by sorry
