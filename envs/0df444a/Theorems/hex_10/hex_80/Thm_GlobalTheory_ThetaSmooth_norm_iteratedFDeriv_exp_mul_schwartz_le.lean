-- Prove2me | Theorems.hex_10.hex_80.Thm_GlobalTheory_ThetaSmooth_norm_iteratedFDeriv_exp_mul_schwartz_le
-- name    : GlobalTheory.ThetaSmooth.norm_iteratedFDeriv_exp_mul_schwartz_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:26:23.679119+00:00
-- url     : https://prove2.me/theorems/1080881d-6801-5320-b457-3f3fa7aafa27
-- title:
--   Theta Smooth: norm iterated FDeriv exp mul schwartz le
-- statement:
--   The Theta Smooth construction uses the norm iterated FDeriv exp mul schwartz le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffThetaTransformAdelicSchwartzRealDirection.lean#L24-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffThetaTransformAdelicSchwartzRealDirection.lean#L24-L55

import Mathlib
import Definitions.hex_09.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingInl
import Definitions.hex_11.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ImportsBis
import Definitions.hex_bb.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemRatPairIff
import Definitions.hex_76.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffTsumOfLocallySummableBoundsStatement
import Definitions.hex_77.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanStandardCharEqExpRealLinearStatement
import Definitions.hex_d9.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormIteratedFDerivCexpPhaseLeStatement
import Definitions.hex_fc.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzShiftIteratedFDerivBoundStatement
import Definitions.hex_41.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SummableRationalSchwartzBruhatMulPolynomialDecayStatement
import Definitions.hex_6e.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxCoordsRealFamilyArchimedeanLinearStatement
import Definitions.hex_c9.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffThetaTransformAdelicSchwartzRealDirection
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open IsDedekindDomain NumberField MeasureTheory
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix Formalism.IndefR.Datum
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chr incM)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped Classical ContDiff
noncomputable section
open GlobalTheory GlobalTheory.ThetaSmooth

theorem GlobalTheory.ThetaSmooth.norm_iteratedFDeriv_exp_mul_schwartz_le {V E : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (f : SchwartzMap V ℂ) (B : V →L[ℝ] E →L[ℝ] ℂ) (h : E → ℂ) (hh : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h)
    (hre : ∀ y t, (B y t + h t).re = 0) (a : V) (p : E →L[ℝ] V) (n M : ℕ) (R : ℝ) :
    ∃ C : ℝ, ∀ y t, ‖t‖ ≤ R →
      ‖iteratedFDeriv ℝ n (fun t => Complex.exp (B y t + h t) * f (y + a + p t)) t‖ ≤ C * ((1 + ‖y‖) ^ M)⁻¹ := by sorry
