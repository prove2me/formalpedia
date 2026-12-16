-- Prove2me | Theorems.hex_1b.hex_9c.Thm_GlobalTheory_T_thetaFamilySectionEquivariance_smul_of_ne_zero
-- name    : GlobalTheory.T.thetaFamilySectionEquivariance_smul_of_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T16:40:33.126009+00:00
-- url     : https://prove2.me/theorems/1b9cafbc-8c83-5601-83dc-0511b82ff4f1
-- title:
--   T: theta Family Section Equivariance smul of ne zero
-- statement:
--   The T construction uses the theta Family Section Equivariance smul of ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaFamilySectionEquivarianceSmulOfNeZeroStatement.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaFamilySectionEquivarianceSmulOfNeZeroStatement.lean#L14-L15

import Mathlib
import Definitions.hex_a1.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFamilySectionEquivarianceSmulOfNeZero
import Mathlib
import Definitions.hex_8f.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LabExt
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_08.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_SeriesFrame
import Definitions.hex_75.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecTw
import Definitions.hex_e6.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFamilySectionEquivarianceSmulOfNeZeroStatement
import Theorems.hex_7a.hex_d3.Thm_GlobalTheory_TUniq_MapBy_lab
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.thetaFamilySectionEquivariance_smul_of_ne_zero : ∀ (R : Type) [CommRing R] [IsDomain R] (D : DegPre R) (A : PolAV (Sp (FractionRing R))) (F : Type) [Field F] [Algebra (FractionRing R) F] (N : ℕ) lab E, Eqv D A F N lab E → ∀ c : Fˣ, ∃ E', Eqv D A F N lab E' ∧ ∀ s j, (E' s).f j = liftFun A.A _ (fnF F c.val) * (E s).f j := by sorry
