-- Prove2me | Theorems.hex_2f.hex_c7.Thm_GlobalTheory_CompanionTheory_ModelS_model_of_ops
-- name    : GlobalTheory.CompanionTheory.ModelS.model_of_ops
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-07T18:25:45.74216+00:00
-- url     : https://prove2.me/theorems/2fc77ead-4fbe-5e65-9e0b-621833bc2c61
-- title:
--   Model S: model of ops
-- statement:
--   The Model S construction uses the model of ops property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealModelExists.lean#L68-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealModelExists.lean#L68-L148

import Mathlib
import Definitions.hex_12.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrderedCechToCatCochainsOneApplyValueAtSubset
import Definitions.hex_0f.hex_db.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RightDerivativeRealLieHomStatement
import Definitions.hex_eb.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RightDerivativePreservesEquivariantStatement
import Definitions.hex_d2.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RightDerivativeLowerBlockAtOneStatement
import Definitions.hex_cb.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InducedFunctionSmoothStatement
import Definitions.hex_aa.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InducedFunctionAtOneStatement
import Definitions.hex_fc.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InducedFunctionParabolicEquivariantStatement
import Definitions.hex_7e.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InducedFunctionDerivativeAtOneStatement
import Definitions.hex_09.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InducedFunctionKHighestWeightStatement
import Definitions.hex_4d.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InducedFunctionKFiniteStatement
import Definitions.hex_e9.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaParabolicUnitaryStatement
import Definitions.hex_16.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsHaarUnitaryGroupStatement
import Definitions.hex_83.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralRightDerivativeEqZeroStatement
import Definitions.hex_0f.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KActionSkewAdjointL2Statement
import Definitions.hex_36.hex_93.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_L2InnerProductHermitianFormStatement
import Definitions.hex_46.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqZeroOnUnitaryOfVanishAtOneStatement
import Definitions.hex_50.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsKFiniteSubmoduleContainingStatement
import Definitions.hex_4c.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CenterActsByScalarOnCyclicStatement
import Definitions.hex_4a.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandInvariantEvalLowestStatement
import Definitions.hex_f6.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandInvariantCommuteGeneratorStatement
import Definitions.hex_11.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandInvariantCommuteOfCommuteStatement
import Definitions.hex_4f.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandValuePermInvariantStatement
import Definitions.hex_17.hex_79.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsPermShiftedWeightEqInfCharStatement
import Definitions.hex_cd.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HighestWeightMemConeStatement
import Definitions.hex_fc.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealModelExists
import Theorems.hex_28.hex_40.Thm_Formalism_DivisionValues_GluingInclusion_sep
import Theorems.hex_13.hex_35.Thm_Formalism_FourierDecayAlt_P_Dual_alg
import Theorems.hex_bf.hex_c2.Thm_Formalism_FourierDecayAlt_P_G9_gen
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_fe.hex_80.Thm_GlobalTheory_Dec_GelfSepProof_gen
import Theorems.hex_a5.hex_b5.Thm_GlobalTheory_Dec_GelfSepProof_sep
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset MeasureTheory
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open PositivityTheory.RgTw (Mat)
open GlobalTheory.CompanionTheory.GLK (e1 e2 f1)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ModelS
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.ModelS.model_of_ops (lam : Fin n → ℤ) (lev : Fin n → ℕ) (hlev : IsLev lam lev)
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (F1 F2 : Fin n → Fin n → Module.End ℂ V) (f : V)
    (ev : V →ₗ[ℂ] ℂ) (gl1 : Formalism.REAL.GlRel F1) (gl2 : Formalism.REAL.GlRel F2)
    (cm : ∀ a b c d, F1 a b * F2 c d = F2 c d * F1 a b)
    (unitK : ∀ a b (x y : V), ⟪kF F1 F2 a b x, y⟫_ℂ = ⟪x, kF F1 F2 b a y⟫_ℂ)
    (gen : ∀ x : V, ∃ T ∈ alg F1 F2, T f = x) (S₀ : Submodule ℂ V) (fd : FiniteDimensional ℂ S₀) (hf : f ∈ S₀)
    (st : ∀ a b, ∀ w ∈ S₀, kF F1 F2 a b w ∈ S₀) (hw : f ∈ hwSp F1 F2 (muQ lam lev)) (hev : ev f ≠ 0)
    (e1l : ∀ a b v, lev b ≤ lev a → a ≠ b → ev (F1 a b v) = 0) (e1d : ∀ a v, ev (F1 a a v) = (lam a : ℂ) * ev v)
    (e2l : ∀ a b v, lev b ≤ lev a → a ≠ b → ev (barF F2 a b v) = 0)
    (e2d : ∀ a v, ev (barF F2 a a v) = (yZ lam lev a : ℂ) * ev v)
    (sep : ∀ S : Submodule ℂ V, FiniteDimensional ℂ S → (∀ a b, ∀ w ∈ S, kF F1 F2 a b w ∈ S) → (∀ w ∈ S, ev w = 0) →
      ∀ w ∈ S, w = 0) : Nonempty (Model lam lev) := by sorry
