-- Prove2me | Theorems.hex_1a.hex_27.Thm_KStar_TotallyRealRoots_length_twistInvOver_of_eq
-- name    : KStar.TotallyRealRoots.length_twistInvOver_of_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:33:46.901078+00:00
-- url     : https://prove2.me/theorems/1a2787a3-a7f4-5401-ad30-9159e52d9c84
-- title:
--   Totally Real Roots: length twist Inv Over of eq
-- statement:
--   The Totally Real Roots construction uses the length twist Inv Over of eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/TotallyRealRoots/RestrictScalarsTwistInvOver.lean#L100-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/TotallyRealRoots/RestrictScalarsTwistInvOver.lean#L100-L102

import Definitions.hex_92.hex_b1.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_FinrankAdjoinRootsEqRootDeg
import Definitions.hex_11.hex_ee.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_GalAbelian
import Definitions.hex_b5.hex_5b.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_SumArith
import Definitions.hex_6d.hex_7f.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_Generate
import Definitions.hex_cb.hex_5e.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_EqOneOfMemPrincOne
import Definitions.hex_ee.hex_23.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IrreducibleSpans_CostCond
import Definitions.hex_9f.hex_dc.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_SelmerDuality_LengthFrac
import Definitions.hex_80.hex_8b.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_RestrictScalarsTwistInvOver
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KStar KStar.TotallyRealRoots
open IsDiscreteValuationRing
variable (l : ℕ) [Fact l.Prime] (O : Type*) [CommRing O] [Algebra ℤ_[l] O]
variable {l O}
variable [IsDomain O] [IsDiscreteValuationRing O]
  (K : Type*) [Field K] [Algebra O K] [IsFractionRing O K]

theorem KStar.TotallyRealRoots.length_twistInvOver_of_eq {U : Subgroup ℤ_[l]ˣ} {tr n : ℕ} (h : nu l U tr = n) :
    Module.length O (twistInvOver l O (Selmer.FracMod O K) U tr) = n * addVal O (l : O) := by sorry
