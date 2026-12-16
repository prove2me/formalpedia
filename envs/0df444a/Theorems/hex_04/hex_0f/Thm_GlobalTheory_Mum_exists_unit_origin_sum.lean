-- Prove2me | Theorems.hex_04.hex_0f.Thm_GlobalTheory_Mum_exists_unit_origin_sum
-- name    : GlobalTheory.Mum.exists_unit_origin_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T08:08:21.021544+00:00
-- url     : https://prove2.me/theorems/040fdad7-8838-590d-bf6b-20424a905831
-- title:
--   Mum: exists unit origin sum
-- statement:
--   The Mum construction uses the exists unit origin sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitAdicSumOriginValuesIntegralFamily.lean#L23-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitAdicSumOriginValuesIntegralFamily.lean#L23-L98

import Mathlib
import Definitions.hex_31.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsLeadOfUnif
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_08.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_SeriesFrame
import Definitions.hex_d7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_BijectiveSmulChartSec
import Definitions.hex_4b.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StalkOfInjective
import Definitions.hex_21.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrigVal
import Definitions.hex_f7.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRigidifiedValueAtOriginStatement
import Definitions.hex_ca.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidifiedValueAtOriginMemIdealPowOfVanishesStatement
import Definitions.hex_2f.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitRigidifiedValueAtOriginStatement
import Definitions.hex_35.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdicSumNullFamilyCompleteLocalStatement
import Definitions.hex_c1.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidifiedValueAtOriginPullbackDegenerationStatement
import Definitions.hex_02.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpansionOriginValuesSumModPowStatement
import Definitions.hex_f1.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitAdicSumOriginValuesIntegralFamily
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
noncomputable section
open GlobalTheory GlobalTheory.Mum

theorem GlobalTheory.Mum.exists_unit_origin_sum : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R], Base R → ∀ (D : DegData R (maximalIdeal R)) (C : LabCover D) (k : ℕ), 1 ≤ k → ∀ b₀ : D.toPre.SecB k 0, eSec D.toPre.P.A (closedPoint R) ∈ nonzeroLocus b₀ → ∀ F₀ : IntFam (maximalIdeal R) D.toPre k, F₀.Lead 0 b₀ → ∃ s₀ : R, IsUnit s₀ ∧ ∀ (W : Type) [CommRing W] [IsDomain W] [IsLocalRing W] (T : Trait C W) (σ' : H0 T.U.LG.L k) (f' : ∀ x, T.D'.toPre.SecB k x), (∀ x, PullB T.hD x (F₀.f (T.hD.xe x)) (f' x)) → (∀ e, T.U.ExpandsAt e k σ' f') → ∀ J', Good T.U.LG.L (cpt W) J' → sval σ' (unitW T.G) (cpt W) J' = stalkOf (cpt W) (T.φ s₀) * (val T.U.LG.rig (idW W) (cpt W) J').val ^ k := by sorry
