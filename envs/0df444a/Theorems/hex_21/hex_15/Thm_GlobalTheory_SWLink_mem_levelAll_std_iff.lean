-- Prove2me | Theorems.hex_21.hex_15.Thm_GlobalTheory_SWLink_mem_levelAll_std_iff
-- name    : GlobalTheory.SWLink.mem_levelAll_std_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:21:21.836806+00:00
-- url     : https://prove2.me/theorems/21158e19-565e-5a36-9fa9-c3d7166eac55
-- title:
--   SWLink: mem level All std iff
-- statement:
--   The SWLink construction uses the mem level All std iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StandardCompactUnderWittChart.lean#L38-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StandardCompactUnderWittChart.lean#L38-L52

import Mathlib
import Definitions.hex_a5.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockMatrixTwoByTwoFinTranspose
import Definitions.hex_57.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyAlgebraMapMemIntegers
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsLatticeFrameIsMajorantFrame
import Definitions.hex_b5.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OfInfProjInfMulOfFinProjFin
import Definitions.hex_d7.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardCompactUnderWittChart
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Doubling GlobalTheory.MixModel GlobalTheory.SWLit
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (UA incM ratU)
open GlobalTheory.WeilM (Darboux symp schA thetaSum UG)
open GlobalTheory.SiegelFormula (coord)
open scoped GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SWLink
noncomputable section
open GlobalTheory GlobalTheory.SWLink
open GlobalTheory.AdelicU

theorem GlobalTheory.SWLink.mem_levelAll_std_iff {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {σ : E →ₐ[F] E} (hc : IsCMExt F E σ) {k : ℕ} (J : Matrix (Fin k) (Fin k) E) (x : GAd σ J) :
    x ∈ levelAll σ J (stdLattice E k) 1 ↔
      (∀ v i j, compFin F E v ((matHom _ σ J x).1 i j) ∈ intLoc F E v ∧
        compFin F E v ((matHom _ σ J x⁻¹).1 i j) ∈ intLoc F E v) ∧
      ∀ (w : InfinitePlace F) (τ : EmbOver E w),
        (matHom _ σ J x).1.map (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.piInf τ) ∈ Matrix.unitaryGroup (Fin k) ℂ := by sorry
