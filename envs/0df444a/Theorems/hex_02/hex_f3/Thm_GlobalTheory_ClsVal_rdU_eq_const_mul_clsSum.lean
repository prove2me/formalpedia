-- Prove2me | Theorems.hex_02.hex_f3.Thm_GlobalTheory_ClsVal_rdU_eq_const_mul_clsSum
-- name    : GlobalTheory.ClsVal.rdU_eq_const_mul_clsSum
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T15:33:20.174755+00:00
-- url     : https://prove2.me/theorems/02f3591d-e3af-5b48-a8e3-241bfd3a35d7
-- title:
--   Cls Val: rd U eq const mul cls Sum
-- statement:
--   The Cls Val construction uses the rd U eq const mul cls Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/RdUEqConstMulClsSum.lean#L232-L300
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/RdUEqConstMulClsSum.lean#L232-L300

import Mathlib
import Definitions.hex_02.hex_09.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_DatEqZero
import Definitions.hex_5a.hex_48.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFree
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_7e.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_CmHostUnitAddConjEqOne
import Definitions.hex_db.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RationalSchwartzBruhatAlgebraIntegralLinear
import Definitions.hex_12.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HMatMulVecPerCrd
import Definitions.hex_2a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaSeriesTestFunctionHolomorphicWeight
import Definitions.hex_ec.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeVacuaExistUnique
import Definitions.hex_05.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ConstOfNormFactorUnitFr
import Definitions.hex_ba.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FgOfSmulLe
import Definitions.hex_ef.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FramedPointGeneratorIsThetaLevelOne
import Definitions.hex_6d.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsSymplOfSelfDual
import Definitions.hex_1e.hex_02.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AnalyticFibreUnitFrameUniformisation
import Definitions.hex_8d.hex_46.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_UniformisationComponentLatticesMarkings
import Definitions.hex_f0.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ProdLevelOneThetaEqVacuumTheta
import Definitions.hex_e2.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsLiftMarked
import Definitions.hex_e3.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_InjectiveOfKerCountable
import Definitions.hex_74.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_GeometricLiftsOfFrames
import Definitions.hex_0c.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ClassSumEvalComplexPointEqClassicalStatement
import Definitions.hex_14.hex_da.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RdUEqConstMulClsSum
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj GlobalTheory.Dict GlobalTheory.ClsVal
open scoped Classical
open GlobalTheory.ClsVal.Const

theorem GlobalTheory.ClsVal.rdU_eq_const_mul_clsSum : Formalism.MainNotions.ModuliIntegralCharts.H1.ChartIndepSt2 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Geo.Tor.Level H) (Xo : Moduli Dw l) (c : Coeff l) (σ : c.F →+* ℂ) (r : ℕ) (U : Formalism.L2.PjFree.Unf Xo c σ r), GoodEmb c σ → Formalism.L2.PjFree.IsUnf U → 1 ≤ r → l.A = 1 → ∀ (W : UW U) (k : U.Comp) (n : ℕ) (a : (E →+* ℂ) × ℕ → ℕ), Dom a n → ∀ (Dc : Dic Dw c σ (U.X k) W.g Dw.p n a), Dc.e = W.e → ∀ v : TF n W.g, IsVac (U.X k) Dc.bas (H.w0 : E) (tens (stdL E n) (U.X k).Λ) v → ∃ C : ℂ, (∀ x ∈ (U.X k).dom, IsUnitFr (U.X k) x → ∀ (θ : (Fin W.g → ℂ) → ℂ) (κ : ℂ), IsTheta1 (U.X k) Dc.bas Dc.idx (H.w0 : E) x (U.X k).Λ θ → MeanOne (U.X k) Dc.bas Dc.idx x (U.X k).Λ θ → (∀ z : Fin n → Fin W.g → ℂ, ∏ b, θ (z b) = κ * thA (U.X k) Dc.bas Dc.idx v x z) → ‖κ‖ = ‖C‖) ∧ C ≠ 0 ∧ ∀ (d : DeltaDat Xo c n) [Algebra d.c₂.F ℂ], (∀ t : c.F, algebraMap d.c₂.F ℂ (d.eF t) = σ t) → d.IsLev → d.l₂.A = 1 → (∃ _ : StarRing (𝓞 E), IsNab d.Xo₂ d.c₂ d.nab₂) → ∀ cv : (Dw.La →ₗ[𝓞 E] (Fin r → E)) → ℂ, (∀ mk, ‖cv mk‖ = 1) → CvIs d (U.X k) Dc.bas Dc.idx W.e (U.X k).Λ cv → ∀ mk₂ : Dw.La →ₗ[𝓞 E] (Fin r → E), IsMark d.l₂ (U.X k).Λ mk₂ → MarkOver l d.l₂ (U.X k).Λ (W.mark k) mk₂ → (Dw.p = Dw.q → (∀ h : KA l ≤ KA d.l₂, d.r ≫ Xo.s = d.Xo₂.s ≫ Geo.Tor.spMap (IntermediateField.inclusion h).toRingHom) ∨ ∃ (x₀ : (U.X k).dom) (y₂ : FrPt d.Xo₂ d.c₂ ℂ) (A₂ : AnFib (U.X k) Dc.bas Dc.idx W.e x₀ (U.X k).Λ y₂), (letI : Algebra c.F ℂ := σ.toAlgebra; FrOver d y₂ (unC U k x₀)) ∧ A₂.Marked mk₂) → ∀ (Cl : Type) [Fintype Cl] (w : Cl → (Fin n → LevQ Dw d.l₂) → c.F) (La : Cl → GenLat E n) (Nc gam : Cl → ℕ) (vol : c.F) (ep : Cl → c.F) (Vs : Type) [AddCommGroup Vs] [Module c.F Vs] (io : Vs →ₗ[c.F] MvPolynomial (LtN Dw n) c.F) (xs : Cl → Vs), LatsOK d.l₂.M La Nc → (∀ j, io (xs j) ∈ HHa Dw.mult n c.F ComplexEmbedding.conjugate (InPsi H) (fun τ i => a (τ, i))) → ∀ Y : Cl → (Fin n → LevQ Dw d.l₂) → Matrix (Fin n) (Fin r) E, (∀ j, IsRoots d.l₂ (U.X k).Λ mk₂ (Nc j) (Y j)) → ∀ f ∈ sec Xo c a n, IsThClsD Xo c d w La Nc gam vol ep io xs f → ∀ x ∈ (U.X k).dom, Formalism.L2.PjFree.rdU U f k x = C * cv mk₂ * clsSum σ (U.X k) Dc.hr Dc.bas Dc.idx Dc.eL w La Nc gam vol ep (fun j => io (xs j)) (U.X k).Λ v Y x := by sorry
