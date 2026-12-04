-- Prove2me | solution 1 for GlobalTheory.DualSwap.supp_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T20:40:06.182156+00:00
-- url     : https://prove2.me/submissions/10a579d7-94d4-4b6d-b6e3-0f557cec522c

import Mathlib
import Definitions.hex_4b.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitaryOnTheta
import Definitions.hex_2a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsInverseChart
import Definitions.hex_fa.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDualGOfGQ
import Definitions.hex_bf.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDistributionInvariantRationalTargetStatement
import Definitions.hex_6e.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDistributionAutomorphySourceGroup
import Theorems.hex_ab.hex_97.Thm_GlobalTheory_InertTrivial_Gen_inv_mul
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum GlobalTheory.WeilParts MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.DualSwap
variable {D : D7}
variable (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E))
  (ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)) (hS : IsSelfDualC S ΛS) (hT : IsSelfDualC T ΛT)
namespace GlobalTheory.DualSwap
theorem _root_.solution {A : Type} [CommRing A] {n : ℕ} (ε : A) (g : GL (Fin n) A)
    (h : ∀ i j, ε * ((g : Matrix (Fin n) (Fin n) A) - 1) i j = ((g : Matrix (Fin n) (Fin n) A) - 1) i j) (i j : Fin n) :
    ε * (((g⁻¹ : GL (Fin n) A) : Matrix (Fin n) (Fin n) A)ᵀ - 1) i j =
      (((g⁻¹ : GL (Fin n) A) : Matrix (Fin n) (Fin n) A)ᵀ - 1) i j := by
  have h1 : ε • ((g : Matrix (Fin n) (Fin n) A) - 1) = (g : Matrix (Fin n) (Fin n) A) - 1 := Matrix.ext h
  have h2 : ((g⁻¹ : GL (Fin n) A) : Matrix (Fin n) (Fin n) A) - 1 =
      -(((g⁻¹ : GL (Fin n) A) : Matrix (Fin n) (Fin n) A) * ((g : Matrix (Fin n) (Fin n) A) - 1)) := by
    rw [Matrix.mul_sub, Units.inv_mul, Matrix.mul_one, neg_sub]
  have h3 : ε • (((g⁻¹ : GL (Fin n) A) : Matrix (Fin n) (Fin n) A) - 1) =
      ((g⁻¹ : GL (Fin n) A) : Matrix (Fin n) (Fin n) A) - 1 := by
    rw [h2, smul_neg, ← Matrix.mul_smul, h1]
  have h4 := congrArg Matrix.transpose h3
  rw [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_one] at h4
  exact congrFun (congrFun h4 i) j
end GlobalTheory.DualSwap
