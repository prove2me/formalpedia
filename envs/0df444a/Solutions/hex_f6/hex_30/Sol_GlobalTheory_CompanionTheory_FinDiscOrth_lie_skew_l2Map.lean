-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FinDiscOrth.lie_skew_l2Map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T16:58:57.525258+00:00
-- url     : https://prove2.me/submissions/76559cf8-bf66-4611-82b6-0a12a2f7be22

import Mathlib
import Definitions.hex_98.hex_ac.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_InfinitesimalCharacterGlue
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_53.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfIsOpenStab
import Definitions.hex_b0.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfMemSpanK
import Definitions.hex_b0.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareIntegrableSmoothSubmoduleGL
import Definitions.hex_86.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdmissibleDiscreteSpaces
import Definitions.hex_de.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LieSkewAdjointL2
import Definitions.hex_89.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LieSkewAdjointBis
import Theorems.hex_23.hex_4c.Thm_GlobalTheory_CompanionTheory_LieSkew_lie_skew
import Theorems.hex_8f.hex_67.Thm_GlobalTheory_SqIntGL_l2Map_apply
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical InnerProductSpace ComplexConjugate
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs PositivityTheory.Rg.BcB.SpectralAccumulation GlobalTheory.AutomorphicL2Unitary GlobalTheory.SqIntGL
open scoped GlobalTheory.CuspRep.CuspidalL2GL
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FinDiscOrth
namespace GlobalTheory.CompanionTheory.FinDiscOrth
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (N : ℕ) (μ : Measure (GA E N)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] (X : Lie E N) (x y : Sm E N), Continuous x.1 → Continuous y.1 → Continuous (lie E N X x).1 → Continuous (lie E N X y).1 → x ∈ squareIntegrableSmoothSubmoduleGL μ → y ∈ squareIntegrableSmoothSubmoduleGL μ → lie E N X x ∈ squareIntegrableSmoothSubmoduleGL μ → lie E N X y ∈ squareIntegrableSmoothSubmoduleGL μ → ⟪l2Map μ x, l2Map μ (lie E N X y)⟫_ℂ = -⟪l2Map μ (lie E N X x), l2Map μ y⟫_ℂ := by
  intro E _ _ _ N μ _ _ X x y cx cy cXx cXy hx hy hXx hXy
  rw [l2Map_apply μ hx, l2Map_apply μ hy, l2Map_apply μ hXx, l2Map_apply μ hXy,
    GlobalTheory.CompanionTheory.LieSkew.lie_skew E N μ X x y ((mem_l2Sub μ).1 hx) ((mem_l2Sub μ).1 hy)
      ((mem_l2Sub μ).1 hXx) ((mem_l2Sub μ).1 hXy) cx cy cXx cXy, neg_neg]
end GlobalTheory.CompanionTheory.FinDiscOrth
