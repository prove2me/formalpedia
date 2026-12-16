-- Prove2me | Theorems.hex_47.hex_6e.Thm_GlobalTheory_JetChain_eval_jetLin
-- name    : GlobalTheory.JetChain.eval_jetLin
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-11T06:35:42.710103+00:00
-- url     : https://prove2.me/theorems/476ee741-199a-5817-991c-9a897fe99849
-- title:
--   Jet Chain: eval jet Lin
-- statement:
--   The Jet Chain construction uses the eval jet Lin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/JetMapFrameEqApplyQAdaptedCoordinates.lean#L171-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/JetMapFrameEqApplyQAdaptedCoordinates.lean#L171-L193

import Definitions.hex_93.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedVectorEqOfStandardData
import Definitions.hex_78.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsTwIffCanonEq
import Definitions.hex_42.hex_1c.Def_Formalism_LocalToGlobal_KernelLattices_TopPin
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_KernelLattices_InterlaceAll
import Definitions.hex_a6.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JetsInIffStepField
import Definitions.hex_f5.hex_74.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_DiagramFitsSourceRank
import Definitions.hex_02.hex_4c.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_ThetaIsometryFactsHold
import Definitions.hex_59.hex_62.Def_Formalism_LocalRingCardinality_FactDelDualNabla
import Definitions.hex_e0.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DominantWeightPolynomialFunctionalMinorsStatement
import Definitions.hex_8a.hex_67.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpTieAlg
import Definitions.hex_98.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JetMapFrameEqApplyQAdaptedCoordinates
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_ba.hex_e7.Thm_Formalism_L2_Col_KernelArgumentHypothesisScalar_prod
import Theorems.hex_8e.hex_14.Thm_Formalism_L2_Ker_eval_jetLin
import Theorems.hex_f5.hex_cf.Thm_Formalism_L2_Th1_F_EndoZ_T_prod
import Theorems.hex_42.hex_8c.Thm_GlobalTheory_ThetaAlgebraic_Gen_prod
import Theorems.hex_a0.hex_33.Thm_GlobalTheory_ThetaConj_ProdLin_Rel_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open GlobalTheory GlobalTheory.JetChain
open Formalism.L2.Ker

theorem GlobalTheory.JetChain.eval_jetLin {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι] {a b : ℕ}
    (y : ι × Fin b × Fin b → K) (sc : ι → K) (T : MvPowerSeries (DVar ι a b) K)
    (R : MvPolynomial ((ι × Fin b × Fin b) ⊕ DVar ι a b) K) :
    MvPolynomial.eval y (jetLin (fun m => (m.prod fun k n => sc k.1 ^ n) * (m.prod fun _ n => (n.factorial : K)) *
        MvPowerSeries.coeff m T) R) =
      fpair (MvPolynomial.aeval (Sum.elim (fun v => MvPolynomial.C (y v))
        (fun d => MvPolynomial.C (sc d.1) * MvPolynomial.X d)) R) T := by sorry
