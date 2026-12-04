-- Prove2me | Theorems.hex_47.hex_4c.Thm_GlobalTheory_ThetaWitness_ex_eq_of_der
-- name    : GlobalTheory.ThetaWitness.ex_eq_of_der
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T22:51:00.279193+00:00
-- url     : https://prove2.me/theorems/474c31fe-c13f-583e-97aa-c215a238447c
-- title:
--   Theta Witness: ex eq of der
-- statement:
--   The Theta Witness construction uses the ex eq of der property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsDerivAt0CompLinearIff.lean#L37-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsDerivAt0CompLinearIff.lean#L37-L73

import Mathlib
import Definitions.hex_5b.hex_fc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_NonemptyUnitAt
import Definitions.hex_ab.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_UnitFramesGeneratorRatioModulusOne
import Definitions.hex_48.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLinearEquivOfPeriod
import Definitions.hex_ec.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExponentialDerivativeAtZeroIsTangent
import Definitions.hex_9a.hex_54.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsPeriodCompIsometry
import Definitions.hex_63.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsIsoOfSamePeriodMatrixLevel
import Definitions.hex_e8.hex_08.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsDerivAt0CompLinearIff
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.PullbackSections
noncomputable section
open GlobalTheory GlobalTheory.ThetaWitness

theorem GlobalTheory.ThetaWitness.ex_eq_of_der {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {S : Scheme.{0}} {t : SAB H S}
    {y₁ y₂ : Sp ℂ ⟶ S} (hy : y₁ = y₂) {D : Datum H} {g₁ g₂ : ℕ} {ty : Fin g₁ → (E →+* ℂ)}
    {P : D.La →+ (Fin g₁ → ℂ)} (hP : IsPeriod D ty P) {e₁ : (Fin g₁ → ℂ) → (Over.mk y₁ ⟶ t.G)}
    (he₁ : GlobalTheory.UnifPoint.IsExp e₁) (hk₁ : ∀ z, e₁ z = 1 ↔ z ∈ P.range)
    {e₂ : (Fin g₂ → ℂ) → (Over.mk y₂ ⟶ t.G)} (he₂ : GlobalTheory.UnifPoint.IsExp e₂) (hc₂ : {z | e₂ z = 1}.Countable)
    (L : (Fin g₁ → ℂ) ≃ₗ[ℂ] (Fin g₂ → ℂ))
    (huniq : ∀ w w' v, IsDerivAt0 (fun z => (e₁ z).left) w v → IsDerivAt0 (fun z => (e₁ z).left) w' v → w = w')
    (hb : ∀ a, ∃ v, IsDerivAt0 (fun z => (e₁ z).left) (Pi.single a 1) v ∧
      IsDerivAt0 (fun z => (e₂ z).left) (L (Pi.single a 1)) v) :
    ∀ z, (e₁ z).left = (e₂ (L z)).left := by sorry
