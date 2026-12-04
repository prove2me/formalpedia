-- Prove2me | solution 1 for GlobalTheory.KSField.exists_ksMatrix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:06:13.786513+00:00
-- url     : https://prove2.me/submissions/7c27ea28-44ed-40ca-9783-29151e317b8a

import Mathlib
import Definitions.hex_00.hex_69.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsKsMatrixOf
import Definitions.hex_5d.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFiniteAffineCharts
import Definitions.hex_a9.hex_19.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueInvariantVectorFieldOfTangent
import Definitions.hex_b6.hex_39.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LogDerivativePrincipalPolarisationIndependent
import Definitions.hex_c6.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ConstFnZero
import Definitions.hex_de.hex_51.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_KsCocLinear
import Definitions.hex_76.hex_32.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSymmOfKsCoc
import Definitions.hex_aa.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_MatrixIntertwinesAdjoint
import Definitions.hex_ab.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGlobalLocDerOfIsCob
import Definitions.hex_9b.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsConstKOfLocDerK
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_98.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsKsMatrix
import Theorems.hex_ac.hex_88.Thm_GlobalTheory_FinAffineCharts_exists_finite_affine_charts
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_bf.hex_0a.Thm_GlobalTheory_KSField_exists_ksMatrix_of
import Theorems.hex_fd.hex_6b.Thm_GlobalTheory_KS_Cocycle_exists_ksCoc
import Theorems.hex_90.hex_f1.Thm_GlobalTheory_KS_DlogPol_dlog_independent
import Theorems.hex_ac.hex_dc.Thm_GlobalTheory_KS_InvField_main
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_9e.hex_a3.Thm_GlobalTheory_KS_LinDir_ksCoc_linear
import Theorems.hex_4b.hex_7e.Thm_GlobalTheory_KS_ProdLift_main
import Theorems.hex_51.hex_7c.Thm_GlobalTheory_KS_SquareField_main
import Theorems.hex_0f.hex_f3.Thm_GlobalTheory_KS_Sym_exists_symm_of_ksCoc
import Theorems.hex_4d.hex_04.Thm_GlobalTheory_KS_exists_global_locDer_of_isCob
import Theorems.hex_cb.hex_9e.Thm_GlobalTheory_KS_exists_isConstK_of_locDerK
import Theorems.hex_b3.hex_a6.Thm_GlobalTheory_KS_matrix_intertwines_adjoint


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
namespace GlobalTheory.KSField
theorem _root_.solution : Out.Laws → Out.Laws2 → (∀ (S : Scheme.{0}) (P : Out.PolAV S) (M : LB P.A.left), M.IsLB → ∃ t : LB.Gen (Theta P.A M), t.IsGen) → ∀ (K : Type) [Field K] [IsAlgClosed K] (r : ℕ) (P : Out.PolAV (Sp (TrivSqZeroExt K (Fin r → K)))) (P₀ : Out.PolAV (Sp K)) (φ₀ : P₀.A.left ⟶ P.A.left) (g : ℕ) (v : Fin g → (epsR K ⟶ P₀.A)), IsGrpPullback P₀.A P.A (spMap (TrivSqZeroExt.fstHom K K (Fin r → K)).toRingHom) φ₀ → LBIso P₀.L (P.L.pull φ₀) → IsLieBasis v → ∃ Θ : ((Fin r → K) →ₗ[K] K) →ₗ[K] Matrix (Fin g) (Fin g) K, (∀ lam, (Θ lam).IsSymm) ∧ (∀ (f f' : P.A ⟶ P.A) (f₀ f₀' : P₀.A ⟶ P₀.A) (F F' : Matrix (Fin g) (Fin g) K), IsMonHom f → IsMonHom f' → f₀.left ≫ φ₀ = φ₀ ≫ f.left → f₀'.left ≫ φ₀ = φ₀ ≫ f'.left → LBIso (cubeLB P.A ![fst P.A P.A ≫ f, snd P.A P.A] P.L) (cubeLB P.A ![fst P.A P.A, snd P.A P.A ≫ f'] P.L) → (∀ j, IsLieComb (fun i => F i j) v (v j ≫ f₀)) → (∀ j, IsLieComb (fun i => F' i j) v (v j ≫ f₀')) → ∀ lam, F * Θ lam = Θ lam * F'.transpose) ∧ ∀ lam, Θ lam = 0 → ∀ (G : Over (Sp (DualNumber K))) [GrpObj G] (ψ : G.left ⟶ P.A.left), IsGrpPullback G P.A (spMap (dirMap lam)) ψ → ∃ ψ₀ : G.left ⟶ P₀.A.left, IsGrpPullback G P₀.A (spMap (algebraMap K (DualNumber K))) ψ₀ ∧ ∀ io : P₀.A.left ⟶ G.left, io ≫ ψ = φ₀ → io ≫ G.hom = P₀.A.hom ≫ spMap (TrivSqZeroExt.fstHom K K K).toRingHom → io ≫ ψ₀ = 𝟙 _ :=
  GlobalTheory.KSField.exists_ksMatrix_of GlobalTheory.FinAffineCharts.exists_finite_affine_charts GlobalTheory.KS.InvField.main GlobalTheory.KS.DlogPol.dlog_independent GlobalTheory.KS.Cocycle.exists_ksCoc GlobalTheory.KS.LinDir.ksCoc_linear GlobalTheory.KS.Sym.exists_symm_of_ksCoc GlobalTheory.KS.matrix_intertwines_adjoint GlobalTheory.KS.exists_global_locDer_of_isCob GlobalTheory.KS.exists_isConstK_of_locDerK
end GlobalTheory.KSField
