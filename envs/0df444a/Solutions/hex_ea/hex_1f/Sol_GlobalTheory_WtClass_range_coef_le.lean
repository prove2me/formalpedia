-- Prove2me | solution 1 for GlobalTheory.WtClass.range_coef_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:58:05.505151+00:00
-- url     : https://prove2.me/submissions/6ab08fc7-26c7-4819-bc33-ddc93ba521d8

import Mathlib
import Definitions.hex_77.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgWeightHighestWeightExistsUniqueAntitoneStatement
import Definitions.hex_23.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgebraicWeightPolyMatrixMultiplicativeStatement
import Definitions.hex_12.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPolynomialRepGLComplexAlgebraicWeightEvalPointStatement
import Definitions.hex_b5.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBorelEigenvectorOfPolynomialRepGLComplexStatement
import Definitions.hex_8d.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanRationalPointOrbitAlgebraicWeight
import Definitions.hex_54.hex_e3.Def_Formalism_LocalToGlobal_Columns_MtAdWtIrr
import Definitions.hex_f9.hex_7f.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HwFixEx
import Definitions.hex_41.hex_c9.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HwFixLine
import Definitions.hex_7e.hex_cc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_GLDense
import Definitions.hex_38.hex_00.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivChar
import Definitions.hex_86.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoFormsOff
import Definitions.hex_80.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SubsetTwistExceptionalPlaces
import Definitions.hex_92.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrameEquivApply
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_86.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MulVecEqProdSmul
import Definitions.hex_4a.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraicWeightDominantIsoExists
import Theorems.hex_25.hex_99.Thm_GlobalTheory_WtClass_coef_act
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_83.hex_4f.Thm_GlobalTheory_LamTie_IsLam_range


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.WtClass
open Matrix Formalism.L2.NG ReciprocityTheory.Aut Formalism.AUTREP NumberField GlobalTheory.AlgWtHW Filter Topology
variable {n : ℕ} {ι : Type} [Fintype ι]
variable {κ κ' : Type} [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ']
namespace GlobalTheory.WtClass
theorem _root_.solution {G : Type} [Mul G] {Φ : G → Matrix κ κ ℂ} {Φ' : G → Matrix κ' κ' ℂ}
    (hmul : ∀ g h, Φ (g * h) = Φ g * Φ h) (hmul' : ∀ g h, Φ' (g * h) = Φ' g * Φ' h) {u v : κ → ℂ} {u' v' : κ' → ℂ}
    (hspan : ∀ w, w ∈ Submodule.span ℂ (Set.range fun g => Φ g *ᵥ v)) {c c' : ℂ} (hc' : c' ≠ 0)
    (h : ∀ g, c' * coef Φ u v g = c * coef Φ' u' v' g) :
    LinearMap.range (coef Φ u) ≤ LinearMap.range (coef Φ' u') := by
  rintro _ ⟨w, rfl⟩
  have : Submodule.span ℂ (Set.range fun g => Φ g *ᵥ v) ≤ (LinearMap.range (coef Φ' u')).comap (coef Φ u) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨k, rfl⟩
    refine ⟨(c'⁻¹ * c) • (Φ' k *ᵥ v'), ?_⟩
    funext g
    rw [map_smul, Pi.smul_apply, coef_act hmul', coef_act hmul, smul_eq_mul, mul_assoc, ← h, inv_mul_cancel_left₀ hc']
  exact this (hspan w)
end GlobalTheory.WtClass
