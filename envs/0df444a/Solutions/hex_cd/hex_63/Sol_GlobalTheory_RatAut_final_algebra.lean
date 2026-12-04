-- Prove2me | solution 1 for GlobalTheory.RatAut.final_algebra
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T20:12:56.289625+00:00
-- url     : https://prove2.me/submissions/70362804-43b0-49e7-b1b6-e516cb7ffd7c

import Mathlib
import Definitions.hex_d8.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDetSmulSubOne
import Definitions.hex_e8.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussSumNondegenerateFiniteHermitianModuleStatement
import Definitions.hex_fc.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexMapNsmulComapEqAbsNormDetStatement
import Definitions.hex_e1.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalLatticeSelfDualFgFullIndexStatement
import Definitions.hex_41.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralGaussianRealIsometryNoFixedStatement
import Definitions.hex_30.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaTildeHeckeCharSplitMulSignOfNormFormulaStatement
import Definitions.hex_aa.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCartanInvolutionCommQuasiReflectionStatement
import Definitions.hex_c5.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalIsometryVacuumScalarGaussSumIntegralStatement
import Definitions.hex_b6.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteWeilRepEqLatticeIntertwinerMulCharacterStatement
import Definitions.hex_4a.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalSubstitutionThetaHeisenbergUnitaryStatement
import Definitions.hex_3b.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchurLemmaThetaFunctionsOrientedPairStatement
import Definitions.hex_4e.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplitCharacter
import Definitions.hex_b2.hex_40.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitaryMatrixEqProdQuasiReflections
import Definitions.hex_a4.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitaryQuasiReflectionLaws
import Definitions.hex_6c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MapFinNeg
import Definitions.hex_02.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryEqRealMulFiniteSplit
import Definitions.hex_8c.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsThetaFunNeZero
import Definitions.hex_a7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CmHostImaginaryGeneratorNeZero
import Definitions.hex_d4.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDistributionInvariantRationalTarget

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct Kronecker ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RatAut
open GlobalTheory.WeilParts GlobalTheory.FinWeil GlobalTheory.FinWeilO GlobalTheory.FockCompare GlobalTheory.VacUnique GlobalTheory.SplitScalar
variable {D : D7}
open GlobalTheory.SplitDetChar
variable {S T : HSp D} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D}
  {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
  {η : (AE D)ˣ →* Circle} {of oi : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)}
  {sS : D.what₂.Tau → Matrix (Fin S.rank) (Fin S.rank) ℂ} {sT : D.what₂.Tau → Matrix (Fin T.rank) (Fin T.rank) ℂ}
namespace GlobalTheory.RatAut
theorem _root_.solution {c δ z ln li lc I P Q Z e y₁ y₂ s : ℂ} {r₁ r₂ r₃ r₄ : ℝ} {n : ℕ} (p₁ : 0 < r₁) (p₂ : 0 < r₂)
    (p₃ : 0 < r₃) (p₄ : 0 < r₄) (hn : n ≠ 0) (hc : c ≠ 0) (hδ : δ ≠ 0) (hz : z ≠ 0)
    (h1 : ln * I = r₁ * (c⁻¹ * δ * z * li⁻¹)) (h2 : I * P = r₂ * e * (Q * δ))
    (h3 : y₁ * (lc * ln) * (Z * P) = r₃) (h4 : y₂ * (lc * li) * (Z * Q) = r₄) (h5 : ln ^ 2 = n) (h6 : z * y₂ = s * y₁) :
    ∃ r : ℝ, 0 < r ∧ c * e = r * s := by
  have q₁ : (r₁ : ℂ) ≠ 0 := by exact_mod_cast p₁.ne'
  have q₂ : (r₂ : ℂ) ≠ 0 := by exact_mod_cast p₂.ne'
  have q₃ : (r₃ : ℂ) ≠ 0 := by exact_mod_cast p₃.ne'
  have q₄ : (r₄ : ℂ) ≠ 0 := by exact_mod_cast p₄.ne'
  have qn : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have hli : li ≠ 0 := by
    rintro rfl
    apply q₄
    rw [← h4]; ring
  have h7 : c * li * ln * I = r₁ * δ * z := by
    rw [mul_assoc, h1]; field_simp
  have h8 : c * li * ln * r₂ * e * Q = r₁ * z * P := by
    refine mul_right_cancel₀ hδ ?_
    linear_combination P * h7 - c * li * ln * h2
  refine ⟨r₁ * r₃ / (r₂ * r₄ * n), by positivity, ?_⟩
  push_cast
  field_simp
  linear_combination (ln * y₂ * lc * Z) * h8 - (c * e * r₂ * n) * h4 + (r₁ * s) * h3 + (r₁ * ln * lc * Z * P) * h6
    - (c * e * r₂ * y₂ * lc * li * Z * Q) * h5
end GlobalTheory.RatAut
