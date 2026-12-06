-- Prove2me | solution 1 for GlobalTheory.ConjJetComb.jet_of_cjF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:40:18.834486+00:00
-- url     : https://prove2.me/submissions/3af75b66-a0d8-456a-8947-8491a3dd6e19

import Mathlib
import Definitions.hex_94.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EmbLLMem
import Definitions.hex_8d.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairIntAt
import Definitions.hex_1c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightBelow
import Definitions.hex_fd.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TaylorCoeffConjugateSeriesStatement
import Definitions.hex_f4.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaNormBoundHypothesesSatisfiedStatement
import Definitions.hex_b2.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeUnitNormSqNonneg
import Definitions.hex_ac.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralJAndAlgebraicData
import Definitions.hex_1a.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjTorsionTranslateCombinationEntireGaussianGro
import Definitions.hex_d4.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaVacuaConjugatesCmPoints
import Definitions.hex_59.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockVacEqJets
import Definitions.hex_a7.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTwoTorsionCMPointAllConjugates
import Definitions.hex_fd.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsVacuumMovedThetaVacuum
import Definitions.hex_09.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaCombinationJetsAlgebraicConjEqConjSeries
import Theorems.hex_76.hex_01.Thm_GlobalTheory_ConjJetComb_applyAt0_mono
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_88.hex_29.Thm_Formalism_L2_Th1_A_IsDer_map_natCast
import Theorems.hex_f5.hex_cf.Thm_Formalism_L2_Th1_F_EndoZ_T_prod
import Theorems.hex_05.hex_c4.Thm_GlobalTheory_GalTheta_cj_mul
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_4b.hex_69.Thm_GlobalTheory_ProdThetaConj_ConjPair_fnConj_eq
import Theorems.hex_42.hex_8c.Thm_GlobalTheory_ThetaAlgebraic_Gen_prod
import Theorems.hex_8f.hex_48.Thm_GlobalTheory_ThetaConj_CjF_fnConj_eq
import Theorems.hex_a0.hex_33.Thm_GlobalTheory_ThetaConj_ProdLin_Rel_prod
import Theorems.hex_20.hex_b2.Thm_GlobalTheory_ThetaConj_cj_mem
import Theorems.hex_e7.hex_93.Thm_GlobalTheory_ThetaConj_cj_mul
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_e2.hex_89.Thm_ReciprocityTheory_ChartRestriction_L1_Cg_prod
import Theorems.hex_fa.hex_72.Thm_ReciprocityTheory_ChartRestriction_L1_CoeffIn_prod
import Theorems.hex_0c.hex_7b.Thm_ReciprocityTheory_ChartRestriction_L1_Conv_prod
import Theorems.hex_42.hex_c3.Thm_ReciprocityTheory_ChartRestriction_L1_LowUnit_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim GlobalTheory.TestLat
open Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.SumSize GlobalTheory.KerConjMean
open GlobalTheory.ThetaConj
open GlobalTheory GlobalTheory.ConjJetComb
namespace GlobalTheory.ConjJetComb
theorem _root_.solution {D : D7} {N N' : ℕ} {ρ : Qbar →ₐ[ℚ] ℂ} {F F' : VC D N N' → ℂ} (h : CjF D Qbar ρ F F')
    (α : Mono D N N') :
    GL3Theta.applyAt0 D (MvPolynomial.monomial α 1) F ∈ Qbar ∧
      Formalism.MainNotions.StandardLatticesGL3.cj Qbar ρ (GL3Theta.applyAt0 D (MvPolynomial.monomial α 1) F) =
        GL3Theta.applyAt0 D (MvPolynomial.monomial α 1) (fnConj D Qbar ρ F) := by
  rw [h.fnConj_eq, applyAt0_mono, applyAt0_mono]
  set n : ℕ := α.prod fun _ n => n.factorial
  have hn : (n : ℂ) ∈ Qbar := natCast_mem _ n
  refine ⟨mul_mem hn (h.2.2 α).1, ?_⟩
  rw [cj_mul ρ hn (h.2.2 α).1, (h.2.2 α).2, cj_mem ρ hn]
  have : (⟨(n : ℂ), hn⟩ : Qbar) = (n : Qbar) := rfl
  rw [this, map_natCast]
end GlobalTheory.ConjJetComb
