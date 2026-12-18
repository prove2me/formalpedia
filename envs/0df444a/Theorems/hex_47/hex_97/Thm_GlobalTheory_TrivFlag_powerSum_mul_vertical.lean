-- Prove2me | Theorems.hex_47.hex_97.Thm_GlobalTheory_TrivFlag_powerSum_mul_vertical
-- name    : GlobalTheory.TrivFlag.powerSum_mul_vertical
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T06:44:29.738999+00:00
-- url     : https://prove2.me/theorems/4797621a-d9a0-5546-9033-037d1cc57870
-- title:
--   Triv Flag: power Sum mul vertical
-- statement:
--   The Triv Flag construction uses the power Sum mul vertical property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMonomialEqProd.lean#L117-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMonomialEqProd.lean#L117-L178

import Mathlib
import Definitions.hex_bd.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithIntersectionFormExistsStatement
import Definitions.hex_e0.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithClassFormPropertiesStatement
import Definitions.hex_dc.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsTensorProductStatement
import Definitions.hex_c7.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsDualBundleStatement
import Definitions.hex_af.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalHeightBoundedByPrimeWeightsStatement
import Definitions.hex_96.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeDivisorsEffectiveFiniteDisjointStatement
import Definitions.hex_58.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralSubschemePrimeFibreStatement
import Definitions.hex_b4.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightOfRationalSectionViaDivisorStatement
import Definitions.hex_da.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogGreenDifferenceDeterminantLe
import Definitions.hex_d5.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ScaleZeroComp
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_cc.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsAtOfNorms
import Definitions.hex_b9.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsLinearMapMultilinearMapBaseChange
import Definitions.hex_bb.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumEulerCharTwistsFlagTrivialStatement
import Definitions.hex_48.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagTrivialNsmulCharPStatement
import Definitions.hex_48.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiDifferenceVanishesOfInvarianceStatement
import Definitions.hex_4d.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedSubschemeProjOverModLStatement
import Definitions.hex_37.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoverInducedMetricsArithStatement
import Definitions.hex_dd.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMonomialEqProd
import Theorems.hex_59.hex_bd.Thm_Formalism_DivisionValues_GluingInclusion_lg
import Theorems.hex_a1.hex_cc.Thm_Formalism_L2_DIV_IsAbsIrrChar_isIntegral
import Theorems.hex_6d.hex_f1.Thm_GlobalTheory_DvrModel_isIntegral
import Theorems.hex_3d.hex_ae.Thm_GlobalTheory_IsAffineQuotient_isIntegral
import Theorems.hex_80.hex_53.Thm_GlobalTheory_Retract_isIntegral
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ArInt GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.VertForm GlobalTheory.TrivFlag GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.TrueCx
open scoped Classical
open MvPolynomial
open GlobalTheory GlobalTheory.TrivFlag
variable {F : Type} [Field F] [NumberField F] {Y : Var F}

theorem GlobalTheory.TrivFlag.powerSum_mul_vertical (hP : Hypotheses2) (M : TrueGeo.Model Y) {ι : Type} [Fintype ι]
    (A : ι → Adl (cxSt F) Y) (L : ι → HermLB M.p) (m : ℕ+) (Ψ : MvPolynomial ι ℝ →ₗ[ℝ] ℝ)
    (hI : ∀ i, (A i).Induced M (L i) m 0) (hΨ : haveI := M.ar.isIntegral; IsArFun L Y.dim Ψ) (p : ℕ) (hp : p.Prime)
    {N : ℕ} (s : Fin N → ι) (hfl : FlagAt (fun a => A (s a)) p) (i₀ i₁ : ι) (e : A i₁ = { A i₀ with lg := (A i₁).lg })
    (b : ℝ) (hb : 0 ≤ b) (hlg : ∀ v e y, |(A i₀).lg v e y - (A i₁).lg v e y| ≤
      (if resP v = p then b else 0) * (-Real.log (e.w (resP v : AlgebraicClosure F)))) (k : ℕ) (hk : 1 ≤ k) (g : MvPolynomial ι ℝ) :
    Ψ ((∑ a, X (s a) ^ k) * ((X i₀ - X i₁) * g)) = 0 := by sorry
