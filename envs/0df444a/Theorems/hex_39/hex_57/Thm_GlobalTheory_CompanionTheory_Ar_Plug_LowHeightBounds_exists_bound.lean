-- Prove2me | Theorems.hex_39.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_Plug_LowHeightBounds_exists_bound
-- name    : GlobalTheory.CompanionTheory.Ar.Plug.LowHeightBounds.exists_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T08:14:20.141735+00:00
-- url     : https://prove2.me/theorems/3957c1c0-3ff3-5b12-ae75-f7c018354d56
-- title:
--   Low Height Bounds: exists bound
-- statement:
--   The Low Height Bounds construction uses the exists bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsBLieEqSmul.lean#L390-L476
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsBLieEqSmul.lean#L390-L476

import Mathlib
import Definitions.hex_63.hex_41.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ModelSmall
import Definitions.hex_34.hex_d0.Def_Development_AutomorphicSpectrum_Statements_TowerExistence_GoodTowerExistsX
import Definitions.hex_cb.hex_cb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_VolumeInputs
import Definitions.hex_4e.hex_0f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_OverLaUnique
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_6f.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundStatementHolds
import Definitions.hex_6a.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMapToModel
import Definitions.hex_6c.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateInclusionRaynaudExtensionAlgebraicPoint
import Definitions.hex_6b.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearIndependentEvLieOfLieTie
import Definitions.hex_bf.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlCSurjectiveAndLinearIndependentBLie
import Definitions.hex_4a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLieTieOfFrMap
import Definitions.hex_7d.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TestValueEqConstMulReadingSecZ
import Definitions.hex_b0.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_RamifiedEigenLiftsGeneral
import Definitions.hex_a9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocalRingTrivSqZeroExt
import Definitions.hex_c9.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsHTFrameCpAndNonempty
import Definitions.hex_f1.hex_31.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsBLieEqSmul
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io
import Theorems.hex_84.hex_a7.Thm_GlobalTheory_AdLat_Translate_exists_bound
import Theorems.hex_95.hex_8f.Thm_GlobalTheory_CM_FamCompare_exists_bound
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_87.hex_ee.Thm_GlobalTheory_SW_SiegelSum_exists_bound
import Theorems.hex_4e.hex_91.Thm_GlobalTheory_UnitTheta_exists_bound
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open NumberField IsDedekindDomain
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism.L2.Pj GlobalTheory.HTLat GlobalTheory.HTLat.OmegaRank GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.EigenSplit
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Plug GlobalTheory.CompanionTheory.Ar.Plug.LowHeightBounds
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {p : ℕ} [Fact p.Prime] {C : Type} [Field C] [IsAlgClosed C] [CharZero C]
  {v : Valuation C ℝ≥0} {O : Type} [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (Ideal.span {(p : O)}) O] [Algebra ℤ_[p] O] [Algebra ℤ_[p] C] [IsScalarTower ℤ_[p] O C]
  [Algebra c.F C] [StarRing (𝓞 E)]

theorem GlobalTheory.CompanionTheory.Ar.Plug.LowHeightBounds.exists_bound [IsGalois ℚ E] {T : CDVR} {io : c.F →+* T.Fr} {la : HeightOneSpectrum (𝓞 c.F)} {e : ℕ}
    (ho : OverLa la T.V io e) (hpl : (p : 𝓞 c.F) ∈ la.asIdeal) (y₀ : IntFr Xo c T io) (hy : y₀.IsAlg)
    (k : letI := io.toAlgebra; T.Fr →ₐ[c.F] C) (kO : T.V →+* O) (P : Point p v O (𝓞 E))
    (ψ : P.A.A.left ⟶ Xo.univ.t.G.left) (z : FrPt Xo c C)
    (hP : letI := io.toAlgebra; PointOver P y₀.1.x k.toRingHom kO ψ) (hz : letI := io.toAlgebra; FrMap k y₀.1 z)
    {w : FrPt Xo c C} (h : IsHTChange P ψ z w) :
    ∃ t : Ix Dw → Cˣ, FrBor t z w ∧ v (t none : C) = 1 ∧ ∀ s : (Σ τ : E →+* ℂ, Fin (Dw.mult τ)),
      |Real.log (v (t (some s) : C)) / Real.log (v (p : C))| ≤ exTwo E p := by sorry
