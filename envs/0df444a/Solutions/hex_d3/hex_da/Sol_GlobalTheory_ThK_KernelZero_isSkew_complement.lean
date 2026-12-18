-- Prove2me | solution 1 for GlobalTheory.ThK.KernelZero.isSkew_complement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T12:02:16.651635+00:00
-- url     : https://prove2.me/submissions/cc915d8e-5cdb-4f31-97b0-3c61697fbd16

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c9.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPairOfIsTriple
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_2a.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaEvaluationZeroConeStatement
import Definitions.hex_1a.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneSecondVariableStatement
import Definitions.hex_3f.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGoodSchrodingerModelStatement
import Definitions.hex_c8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharactersRestrictionEta
import Definitions.hex_8d.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneLeftInverseExistsStatement
import Definitions.hex_be.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneComplementSkewHermitianStatement
import Definitions.hex_ff.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneComplementSignatureStatement
import Definitions.hex_6a.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneComplementLatticeStatement
import Definitions.hex_0b.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneComplementDualLatticeStatement
import Definitions.hex_5c.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneComplementCartanStatement
import Definitions.hex_03.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneComplementSplitBasisStatement
import Definitions.hex_85.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSkewComplement
import Theorems.hex_5e.hex_2f.Thm_GlobalTheory_T_adapted_plane_complement_cartan
import Theorems.hex_10.hex_7b.Thm_GlobalTheory_T_adapted_plane_complement_dual_lattice
import Theorems.hex_a0.hex_3a.Thm_GlobalTheory_T_adapted_plane_complement_lattice
import Theorems.hex_c6.hex_d3.Thm_GlobalTheory_T_adapted_plane_complement_signature
import Theorems.hex_c4.hex_ff.Thm_GlobalTheory_T_adapted_plane_complement_skew_hermitian
import Theorems.hex_fa.hex_c9.Thm_GlobalTheory_T_adapted_plane_complement_split_basis
import Theorems.hex_1e.hex_66.Thm_GlobalTheory_T_adapted_plane_left_inverse_exists


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.KernelZero
namespace GlobalTheory.ThK.KernelZero
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E), B.IsGood σ → ∀ (n n₁ : ℕ) (W : Spc F E n) (W₁ : Spc F E n₁) (H : Plane E n n₁) (i₀ i₁ r s : ℕ),
    W.IsSkew σ B r s → H.IsAdapted σ B W W₁ i₀ i₁ → W₁.IsSkew σ B (r - 1) (s - 1) := by
  intro F E _ _ _ _ _ σ B hB n n₁ W W₁ H i₀ i₁ r s hW hH
  obtain ⟨P, hP⟩ := GlobalTheory.T.adapted_plane_left_inverse_exists F E σ B hB n n₁ W W₁ H i₀ i₁ r s hW hH
  exact ⟨GlobalTheory.T.adapted_plane_complement_skew_hermitian F E σ B hB n n₁ W W₁ H i₀ i₁ r s hW hH, GlobalTheory.T.adapted_plane_complement_signature F E σ B hB n n₁ W W₁ H i₀ i₁ r s hW hH P hP,
    GlobalTheory.T.adapted_plane_complement_lattice F E σ B hB n n₁ W W₁ H i₀ i₁ r s hW hH P hP, GlobalTheory.T.adapted_plane_complement_dual_lattice F E σ B hB n n₁ W W₁ H i₀ i₁ r s hW hH,
    GlobalTheory.T.adapted_plane_complement_cartan F E σ B hB n n₁ W W₁ H i₀ i₁ r s hW hH P hP, GlobalTheory.T.adapted_plane_complement_split_basis F E σ B hB n n₁ W W₁ H i₀ i₁ r s hW hH⟩
end GlobalTheory.ThK.KernelZero
