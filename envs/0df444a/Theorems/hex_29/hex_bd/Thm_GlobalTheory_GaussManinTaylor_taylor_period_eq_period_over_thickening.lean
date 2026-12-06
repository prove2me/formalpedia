-- Prove2me | Theorems.hex_29.hex_bd.Thm_GlobalTheory_GaussManinTaylor_taylor_period_eq_period_over_thickening
-- name    : GlobalTheory.GaussManinTaylor.taylor_period_eq_period_over_thickening
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T02:18:19.142508+00:00
-- url     : https://prove2.me/theorems/29bdf6ed-672d-5d87-be35-8277b750a7cc
-- title:
--   Gauss Manin Taylor: taylor period eq period over thickening
-- statement:
--   The Gauss Manin Taylor construction uses the taylor period eq period over thickening property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TaylorPeriodEqPeriodOverThickening.lean#L38-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TaylorPeriodEqPeriodOverThickening.lean#L38-L142

import Mathlib
import Definitions.hex_3a.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTaylorExpansionOrderOne
import Definitions.hex_67.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FstTszeSec
import Definitions.hex_55.hex_91.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPeriodHom
import Definitions.hex_c6.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNilpotentOfComap
import Definitions.hex_33.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TaylorPolynomialEvalAlgebraFormalProperties
import Definitions.hex_f6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdEqZeroOfSuccLe
import Definitions.hex_8d.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmallChartPairAlongLinearMapStatement
import Definitions.hex_c4.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicPointExtOfIsSeparatedStatement
import Definitions.hex_5b.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAnalyticChartsRealizationOfAffineStatement
import Definitions.hex_fa.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodClassLinearRelationUniqueOfNilpotentStatement
import Definitions.hex_98.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodOverRingRestrictFamilyClassStatement
import Definitions.hex_8c.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodConstExtStatement
import Definitions.hex_2c.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CloseTaylorShiftStatement
import Definitions.hex_71.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsParameterTaylorExpansionHomApplyOfParamOnlyStatement
import Definitions.hex_83.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsParameterTaylorExpansionHomFibreDerivationStatement
import Definitions.hex_98.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSliceZeroIsTayStatement
import Definitions.hex_af.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TaylorRestrictionSubMemIdealMapStatement
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTaylorAlgHomHolomorphicNilpotentStatement
import Definitions.hex_77.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPointsTranslationFamilyChartsThickeningsStatement
import Definitions.hex_c2.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TaylorPeriodEqPeriodOverThickening
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj Filter Topology TopologicalSpace TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.AnPer GlobalTheory.PeriodFamily
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.GaussManinTaylor

theorem GlobalTheory.GaussManinTaylor.taylor_period_eq_period_over_thickening : ∀ {I : Type} [Fintype I] [DecidableEq I] {g : ℕ} {Λ : Type} [AddCommGroup Λ] {F : Fam I g Λ} {F₀ : Fam Empty g Λ} {B D : Type} [CommRing B] [CommRing D] [Algebra ℂ D] {X X₀ : Scheme.{0}} {s : X ⟶ Sp B} {s₀ : X₀ ⟶ Sp ℂ} {σ : B →+* Hol F.V} (e : Unif F s σ) (u₀ : Unif F₀ s₀ (algebraMap ℂ (Hol F₀.V))), X.IsSeparated → X₀.IsSeparated → 0 ∈ F.V → (∀ z, z ∈ F₀.V) → (∀ l z, F₀.τ l z = F.τ l 0) → ∀ (φ₀ : X₀ ⟶ X), (∀ p : Tot Empty g, u₀.E p ≫ φ₀ = e.E (0, p.2)) → ∀ (π : D →ₐ[ℂ] ℂ), IsNilpotent (RingHom.ker π) → ∀ {J : Ideal D} (dl : DividedPowers J), (∀ d ∈ J, π d = 0) → ∀ (N : ℕ) (t : I → D), (∀ i, π (t i) = 0) → (∀ s : Fin (N + 1) → I, ∏ a, t (s a) = 0) → ∀ (j : B →+* D), (∀ b, j b = GlobalTheory.PeriodFamily.taylor N t (σ b).fn) → ∀ (s' : X₀ ⟶ Sp D), s' = s₀ ≫ spMap (π : D →+* ℂ) → ∀ (n : IsMor (dp0 B) s dl s' j φ₀) (ψ : X₀ ⟶ X₀) (k : IsMor (dp0 ℂ) s₀ dl s' (algebraMap ℂ D) ψ), ψ = 𝟙 X₀ → ∀ (c : FirstDeRham s) (per : Λ →+ Hol F.V), IsPeriod e c per → ∀ {io : Type} (S : Finset io) (d : io → D) (a : io → FirstDeRham s₀) (p : io → Λ → ℂ) (p' : io → (Λ →+ Hol F₀.V)), (∀ i l, p' i l = algebraMap ℂ _ (p i l)) → (∀ i, IsPeriod u₀ (a i) (p' i)) → n.pull1 c = ∑ i ∈ S, d i • k.pull1 (a i) → ∀ l, ∑ i ∈ S, d i * algebraMap ℂ D (p i l) = GlobalTheory.PeriodFamily.taylor N t (per l).fn := by sorry
