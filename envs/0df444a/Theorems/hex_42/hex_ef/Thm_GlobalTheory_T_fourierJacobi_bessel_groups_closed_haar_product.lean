-- Prove2me | Theorems.hex_42.hex_ef.Thm_GlobalTheory_T_fourierJacobi_bessel_groups_closed_haar_product
-- name    : GlobalTheory.T.fourierJacobi_bessel_groups_closed_haar_product
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T06:45:50.249222+00:00
-- url     : https://prove2.me/theorems/42eff068-f425-5f63-8f59-3d52ea4464fc
-- title:
--   T: fourier Jacobi bessel groups closed haar product
-- statement:
--   The T construction uses the fourier Jacobi bessel groups closed haar product property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FourierJacobiBesselGroupsClosedHaarProductStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FourierJacobiBesselGroupsClosedHaarProductStatement.lean#L9-L10

import Mathlib
import Definitions.hex_d3.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierJacobiBesselGroupsClosedHaarProduct
import Mathlib
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_c0.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierJacobiBesselGroupsClosedHaarProductStatement
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.MixModel GlobalTheory.MixPer
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.fourierJacobi_bessel_groups_closed_haar_product : ∀ (D : D7) (S S₀ A L : HSp D) (ρ : ℕ) (d : HypDec S S₀ ρ) (o : OrthDec S₀ A L) (ν : Measure (flagN d)) (𝓝 : Set (flagN d)), GlobalTheory.Per.IsUnitN S d.e ν 𝓝 → (IsClosed (jacGrp d : Set (GA D S)) ∧ ∀ μ : Measure (GA D S₀), μ.IsHaarMeasure → (semiMeas (flagN d) d.emb0 μ ν).IsHaarMeasure) ∧ IsClosed (besGrp d o : Set (GA D S)) ∧ ∀ μ : Measure (GA D A), μ.IsHaarMeasure → (semiMeas (flagN d) (embA d o) μ ν).IsHaarMeasure := by sorry
