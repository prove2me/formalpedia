-- Prove2me | Theorems.hex_36.hex_25.Thm_GlobalTheory_FlagMoment_dens22_chTwo
-- name    : GlobalTheory.FlagMoment.dens22_chTwo
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T20:15:35.07015+00:00
-- url     : https://prove2.me/theorems/3625d79d-4167-579f-ae58-44f867340e76
-- title:
--   Flag Moment: dens22 ch Two
-- statement:
--   The Flag Moment construction uses the dens22 ch Two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VandermondeIntegralDensity.lean#L268-L312
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VandermondeIntegralDensity.lean#L268-L312

import Mathlib
import Definitions.hex_51.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernDensity
import Definitions.hex_c1.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacobianDensityHermitianMetrics
import Definitions.hex_3c.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacobiDensityWeightedThetaIntegralZero
import Definitions.hex_e9.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentTriangularFactorUnique
import Definitions.hex_5a.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeadingMinorsUnipotentMul
import Definitions.hex_f6.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetTriangularConjugateEqDiagonalRatio
import Definitions.hex_ce.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinorsNonzeroAeStatement
import Definitions.hex_a2.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaDecompositionDifferentiableStatement
import Definitions.hex_1e.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaJacobianDeterminantStatement
import Definitions.hex_7d.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantBilinearTraceFormulaStatement
import Definitions.hex_ff.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDiagonalEntryConjugateStatement
import Definitions.hex_94.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacobianDensityOfTriangularStatement
import Definitions.hex_83.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VandermondeDensitySymmetricStatement
import Definitions.hex_e6.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VandermondeIntegralDensity
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_a3.hex_58.Thm_GlobalTheory_FormalPoint_HasCoords_succ
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_7e.hex_56.Thm_GlobalTheory_PairingLevels_Rep_theta
import Theorems.hex_45.hex_d7.Thm_GlobalTheory_ThickIso_Rel_succ
import Theorems.hex_d8.hex_58.Thm_GlobalTheory_UU_RedOnto_Coords_succ
import Theorems.hex_2b.hex_a4.Thm_GlobalTheory_ZJ_TestNorm_IsLift_theta
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology MeasureTheory Matrix
open GlobalTheory GlobalTheory.HermFrame GlobalTheory.ArInt GlobalTheory.VdmRec GlobalTheory.ArchLim
open GlobalTheory.MixDens (emb jacDens theta)
open GlobalTheory.FlagFibre (Low uni)
open ReciprocityTheory.L2DbarEstimates (V cHess bas)
open scoped ContDiff ComplexOrder Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagMoment
variable {m : ℕ}

theorem GlobalTheory.FlagMoment.dens22_chTwo {r e : ℕ} (G : V (e + 2) → Matrix (Fin r) (Fin r) ℂ) (u : V (e + 2))
    (A : Matrix (Fin (e + 2)) (Fin (e + 2)) ℂ) :
    secondChernDensity e (chTwo G u) A = (∑ σ : Equiv.Perm (Fin (e + 2)), ∑ t : Equiv.Perm (Fin (e + 2)),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((curv G u (bas _ (σ (t 0))) (bas _ (t 0)) *
        curv G u (bas _ (σ (t 1))) (bas _ (t 1))).trace * ∏ p : Fin e, A (σ (t p.succ.succ)) (t p.succ.succ))).re /
      (2 * Real.pi ^ 2 * Real.pi ^ e) := by sorry
