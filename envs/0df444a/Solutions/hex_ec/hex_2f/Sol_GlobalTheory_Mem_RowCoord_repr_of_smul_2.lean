-- Prove2me | solution 2 for GlobalTheory.Mem.RowCoord.repr_of_smul
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-06T03:18:10.085079+00:00
-- url     : https://prove2.me/submissions/9ceb870e-5fec-41ad-b7a9-4e2c534b9e88

import Mathlib
import Definitions.hex_cd.hex_77.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_JoinEquivEqAtReference
import Definitions.hex_51.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BrgStdR
import Definitions.hex_2c.hex_16.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EventuallyCongOne
import Definitions.hex_28.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LamRdefEqSgTrue
import Definitions.hex_c9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReadsDeco
import Definitions.hex_0f.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ClassPresBasic
import Definitions.hex_21.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MulVecMemHatSwap
import Definitions.hex_02.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryEqRealMulFiniteSplit
import Definitions.hex_0f.hex_89.Def_Formalism_LocalToGlobal_Columns_RowFormsGood
import Definitions.hex_34.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsIntegralOfLine
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.RowCoord
open NumberField Module Formalism.DivisionValues Formalism.L2.DIV Formalism.L2.Col
variable {K : Type} [Field K] [NumberField K] [StarRing K]
omit [NumberField K] [StarRing K]
theorem solution {V' W ι' : Type} [AddCommGroup V'] [Module K V'] [AddCommGroup W] [Module ℂ W] [Fintype ι'] (σ : K →+* ℂ)
    (b' : Basis ι' K V') (c0 : V' →ₛₗ[σ] W) (hli : LinearIndependent ℂ fun i => c0 (b' i)) {x y : V'} {μ : ℂ}
    (h : c0 x = μ • c0 y) (j : ι') : σ (b'.repr x j) = μ * σ (b'.repr y j) := by
  classical
  have ex : c0 x = ∑ i, σ (b'.repr x i) • c0 (b' i) := by
    conv_lhs => rw [← b'.sum_repr x, map_sum]
    simp only [LinearMap.map_smulₛₗ]
  have ey : c0 y = ∑ i, σ (b'.repr y i) • c0 (b' i) := by
    conv_lhs => rw [← b'.sum_repr y, map_sum]
    simp only [LinearMap.map_smulₛₗ]
  have h0 := Fintype.linearIndependent_iff.mp hli (fun i => σ (b'.repr x i) - μ * σ (b'.repr y i)) (by
    simp only [sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum, ← ex, ← ey, h, sub_self])
  exact sub_eq_zero.mp (h0 j)
