-- Prove2me | solution 1 for HKOT23.BHH.unitary_tensor_commutes_all_matrices
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:02:42.57983+00:00
-- url     : https://prove2.me/submissions/0c77d52f-066d-4e27-aaa2-15cde648a146

import Definitions.hex_f7.hex_82.Def_HKOT23Verified_HKOT23TensorAlgebra
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_a2.hex_e9.Thm_HKOT23_BHH_tensor_pencil_commutation_complexify
import Theorems.hex_43.hex_2e.Thm_HKOT23_BHH_unitary_tensor_commutes_all_diagonal
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace HKOT23.BHH
open IncoherentPurity.Adaptive (tensorPower)

theorem unitary_tensor_commutes_all_hermitian {d r : ℕ}
    (T : Matrix (Fin r → Fin d) (Fin r → Fin d) ℂ)
    (hT : ∀ U : Matrix.unitaryGroup (Fin d) ℂ,tensorPower U.val r*T=T*tensorPower U.val r)
    (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsHermitian) :
    tensorPower A r*T=T*tensorPower A r := by
  let U := hA.eigenvectorUnitary
  have hU : Commute (tensorPower U.val r) T := (commute_iff_eq _ _).mpr (hT U)
  have hD : Commute (tensorPower (Matrix.diagonal (fun i => (hA.eigenvalues i:ℂ))) r) T :=
    (commute_iff_eq _ _).mpr (unitary_tensor_commutes_all_diagonal T hT _)
  have hU' : Commute (tensorPower U.val.conjTranspose r) T :=
    (commute_iff_eq _ _).mpr (hT U⁻¹)
  have he := ((hU.mul_left hD).mul_left hU').eq
  have hspec : A=U.val*Matrix.diagonal (fun i => (hA.eigenvalues i:ℂ))*U.val.conjTranspose :=
    hA.spectral_theorem
  simpa only [← GKKT.tensorPower_mul,← hspec] using he







end HKOT23.BHH

end
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
open IncoherentPurity.Adaptive (tensorPower)

theorem solution {d r : ℕ}
    (T : Matrix (Fin r → Fin d) (Fin r → Fin d) ℂ)
    (hT : ∀ U : Matrix.unitaryGroup (Fin d) ℂ,tensorPower U.val r*T=T*tensorPower U.val r)
    (A : Matrix (Fin d) (Fin d) ℂ) :
    tensorPower A r*T=T*tensorPower A r := by
  let H : Matrix (Fin d) (Fin d) ℂ := selfAdjointPart ℝ A
  let J : Matrix (Fin d) (Fin d) ℂ := skewAdjointPart ℝ A
  let K := (-Complex.I) • J
  have hH : H.IsHermitian := (selfAdjointPart ℝ A).property.isHermitian
  have hK : K.IsHermitian := by
    apply IsSelfAdjoint.isHermitian
    change star ((-Complex.I) • J)=(-Complex.I) • J
    have hJ : star J=-J := (skewAdjointPart ℝ A).property
    rw [star_smul,star_neg,show star Complex.I=-Complex.I by simp,hJ,neg_neg,
      smul_neg,neg_smul]
  have hdecomp : H+Complex.I • K=A := by
    change H+Complex.I • ((-Complex.I) • J)=A
    rw [smul_smul,mul_neg,Complex.I_mul_I,neg_neg,one_smul]
    exact StarModule.selfAdjointPart_add_skewAdjointPart ℝ A
  rw [← hdecomp]
  apply HKOT23.BHH.tensor_pencil_commutation_complexify T H K
  intro t
  apply HKOT23.BHH.unitary_tensor_commutes_all_hermitian T hT
  exact hH.add (hK.smul (by simp [isSelfAdjoint_iff]))
