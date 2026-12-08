-- Prove2me | Theorems.hex_26.hex_29.Thm_Formalism_MainNotions_TestSideCounting_xiAtP_of_NS
-- name    : Formalism.MainNotions.TestSideCounting.xiAtP_of_NS
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T04:05:54.348344+00:00
-- url     : https://prove2.me/theorems/26296907-f671-58de-a14b-ec181d5cb1f5
-- title:
--   Test Side Counting: xi At P of NS
-- statement:
--   The Test Side Counting construction uses the xi At P of NS property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/RestXiPOfNS.lean#L34-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/RestXiPOfNS.lean#L34-L45

import Definitions.hex_10.hex_7a.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_ValLeOfVK
import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_9b.hex_21.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_RestXiPOfNS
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
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData

theorem Formalism.MainNotions.TestSideCounting.xiAtP_of_NS {CH CE C6 C18 : ℝ} {p : ℕ} {n' : ℕ} [NeZero n'] {O : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] {w : O} {m : ℕ} {r : ℕ}
    {TT : Finset (Fin n')} {d deg : Fin n' → ℕ} {K : ℕ} [NeZero r] [NeZero K] {hk : m + 1 = r + K} {hrk : r ≤ m + 1}
    {Fr : Frames n' r} {N₁ G' : ℕ} {Y : ℝ} {c0 cP κ : ℕ} {bD : ℝ} {nb : ℕ} {B : Fin nb → RRing O n' (r + K)}
    (h14b : ProjectionDerivativeEstimate p O CH CE C6 C18)
    (hN : NSAt CH CE C6 C18 p w r TT d deg K hk hrk Fr N₁ G' Y c0 cP κ bD B) :
    XiAtP p w r TT d deg K hk hrk Fr N₁ G' Y c0 cP κ bD B := by sorry
