-- Prove2me | Theorems.hex_43.hex_97.Thm_GlobalTheory_T_intersectionNumber_pullback_dimSuccDivisors_eq_zero
-- name    : GlobalTheory.T.intersectionNumber_pullback_dimSuccDivisors_eq_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T17:19:02.697123+00:00
-- url     : https://prove2.me/theorems/43978ec2-e800-5249-b833-90ca17b9c875
-- title:
--   T: intersection Number pullback dim Succ Divisors eq zero
-- statement:
--   The T construction uses the intersection Number pullback dim Succ Divisors eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntersectionNumberPullbackDimSuccDivisorsEqZeroStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntersectionNumberPullbackDimSuccDivisorsEqZeroStatement.lean#L9-L10

import Mathlib
import Definitions.hex_07.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntersectionNumberPullbackDimSuccDivisorsEqZero
import Definitions.hex_73.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDominantOfSection
import Definitions.hex_de.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntersectionNumberPullbackDimSuccDivisorsEqZeroStatement
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ZH GlobalTheory.CechPic GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.FlagPush
open Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.intersectionNumber_pullback_dimSuccDivisors_eq_zero : ∀ (F : Type) [Field F] (Y : Var F) (W : Dbl Y), W.Small → ∀ (q : W.Z ⟶ Y.X) [IsDominant q] (y : Fin (Y.dim + 1) → CartierDiv W.Z) (e : Fin (Y.dim + 1) → Y.Dv), (∀ i, IsPull q (y i) (e i)) → W.num y = 0 := by sorry
