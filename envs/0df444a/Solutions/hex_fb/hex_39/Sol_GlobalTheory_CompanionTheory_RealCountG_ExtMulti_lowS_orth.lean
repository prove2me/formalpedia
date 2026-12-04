-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RealCountG.ExtMulti.lowS_orth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T13:26:44.112698+00:00
-- url     : https://prove2.me/submissions/31197286-37dc-4262-aff6-d18e4af92d96

import Mathlib
import Definitions.hex_ec.hex_3e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_HighestVectorsRegularLine
import Definitions.hex_9d.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WtRInjective
import Definitions.hex_21.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryEuclideanModelStatement
import Definitions.hex_84.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCompactLieActionStatement
import Definitions.hex_48.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HighestWeightTensorDecompositionStatement
import Definitions.hex_ab.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeUnitaryActionStatement
import Definitions.hex_7b.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsInvariantExtending
import Theorems.hex_d4.hex_f0.Thm_CompanionTheory_LimBd_URep_UnitaryRep_IsEquivalent_symm
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ
import Theorems.hex_ab.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_zero
import Theorems.hex_e7.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx8_Rep_zero
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_2b.hex_ed.Thm_Formalism_MainNotions_DIV_Inh_IsAdj_zero
import Theorems.hex_fb.hex_a8.Thm_Formalism_MainNotions_LevelRaisingOperators_CommF_zero
import Theorems.hex_75.hex_07.Thm_Formalism_MainNotions_LevelRaisingOperators_Rep_zero
import Theorems.hex_17.hex_7b.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_zero
import Theorems.hex_8d.hex_d0.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_zero
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCountG
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealCountG GlobalTheory.CompanionTheory.RealCountG.ExtMulti
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
namespace GlobalTheory.CompanionTheory.RealCountG.ExtMulti
theorem _root_.solution {D : Fin n → Fin n → Module.End ℂ H} (hU : ∀ a b (x y : H), ⟪D a b x, y⟫_ℂ = ⟪x, D b a y⟫_ℂ)
    {S : Submodule ℂ H} {μ ν : Fin n → ℝ} (hS : ∀ x ∈ S, Formalism.REAL.KHighest (fun _ => true) D μ x) (hne : ν ≠ μ) {y : H}
    (hy : Formalism.REAL.KHighest (fun _ => true) D ν y) (k : ℕ) : ∀ u ∈ lowS D S k, ⟪u, y⟫_ℂ = 0 := by
  induction k with
  | zero =>
    intro x hx
    change x ∈ S at hx
    obtain ⟨a, ha⟩ := Function.ne_iff.1 hne
    have h := hU a a x y
    rw [(hS x hx).1 a, hy.1 a, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at h
    have h' : ((μ a : ℂ) - (ν a : ℂ)) * ⟪x, y⟫_ℂ = 0 := by
      rw [sub_mul, h, sub_self]
    have hd : (μ a : ℂ) - (ν a : ℂ) ≠ 0 := by
      rw [sub_ne_zero]
      exact fun e => ha (Complex.ofReal_injective e).symm
    exact (mul_eq_zero.1 h').resolve_left hd
  | succ k ih =>
    suffices h : lowS D S (k + 1) ≤ (ℂ ∙ y)ᗮ by
      intro u hu
      have := Submodule.mem_orthogonal_singleton_iff_inner_left.1 (h hu)
      exact this
    refine sup_le (fun u hu => Submodule.mem_orthogonal_singleton_iff_inner_left.2 (ih u hu)) ?_
    refine iSup_le fun a => iSup_le fun b => iSup_le fun hab => ?_
    rintro _ ⟨w, hw, rfl⟩
    refine Submodule.mem_orthogonal_singleton_iff_inner_left.2 ?_
    rw [hU, hy.2 b a hab rfl, inner_zero_right]
end GlobalTheory.CompanionTheory.RealCountG.ExtMulti
