-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.JetEx.eNat_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:39:18.596269+00:00
-- url     : https://prove2.me/submissions/ee063fc4-d201-4069-9b78-9d9ffc2e3109

import Mathlib
import Definitions.hex_a6.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JetsInIffStepField
import Definitions.hex_a4.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinAlgOfFinite
import Definitions.hex_aa.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntMulMemInvHalfDifferent
import Definitions.hex_09.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotMemVGsOfMemQE
import Definitions.hex_13.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsPrimesOk
import Definitions.hex_42.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPreHasLetters
import Definitions.hex_73.hex_80.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrdSubConjEqNeg
import Definitions.hex_d7.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GmapToAddSubgroup
import Definitions.hex_96.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmulLatMatOf
import Definitions.hex_da.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetIdLatGmap
import Definitions.hex_90.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_VacuumEntireAndNormalizedJetsAlgebraicStatement
import Definitions.hex_5c.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinAlgJetSet
import Definitions.hex_41.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormalisedFamilySatisfiesEquivarianceLawsStatement
import Definitions.hex_dd.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsWeilOThZeroTriv
import Definitions.hex_96.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMovesOfSelfDual
import Definitions.hex_f3.hex_26.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SpanRangeEmb4EqTop
import Definitions.hex_bf.hex_54.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormalisedFamilyLatticeHypAndSmooth
import Definitions.hex_0d.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AbsNormEqOfSplit
import Definitions.hex_bb.hex_98.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NotDvdDifferent
import Definitions.hex_f2.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianLatticeTransportPreservesSelfDual
import Definitions.hex_02.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DegreeEqTotDeg
import Theorems.hex_6b.hex_ad.Thm_GlobalTheory_CompletedLattice_moves_one
import Theorems.hex_f4.hex_a7.Thm_GlobalTheory_FinWeil_IopSum_sd_of_moves
import Theorems.hex_ae.hex_b0.Thm_GlobalTheory_FourthRootStd_stdOK_of_crv
import Theorems.hex_bf.hex_41.Thm_GlobalTheory_InertSign_ThSp_smul
import Theorems.hex_b6.hex_ae.Thm_GlobalTheory_InertSign_moves_one
import Theorems.hex_7f.hex_da.Thm_GlobalTheory_InertSign_sd_of_moves
import Theorems.hex_23.hex_7c.Thm_GlobalTheory_Mem_Col2_WeilVac_thZero_mem
import Theorems.hex_d5.hex_17.Thm_GlobalTheory_RatEqui_Col_moves_one
import Theorems.hex_fa.hex_b4.Thm_GlobalTheory_RatEqui_Col_sd_of_moves
import Theorems.hex_93.hex_bf.Thm_GlobalTheory_RatEqui_moves_one
import Theorems.hex_92.hex_ee.Thm_GlobalTheory_RatRow_moves_one
import Theorems.hex_31.hex_13.Thm_GlobalTheory_RatRow_sd_of_moves
import Theorems.hex_f9.hex_20.Thm_GlobalTheory_SW_Base_moves_one
import Theorems.hex_f0.hex_57.Thm_GlobalTheory_ThetaStab_moves_one
import Theorems.hex_cb.hex_d0.Thm_GlobalTheory_VacuumScalar_moves_one
import Theorems.hex_c1.hex_c7.Thm_GlobalTheory_VacuumScalar_sd_of_moves
import Theorems.hex_63.hex_25.Thm_GlobalTheory_WeilInter_sd_of_moves
import Theorems.hex_91.hex_21.Thm_GlobalTheory_WeilTheta_sd_of_moves
import Theorems.hex_89.hex_5c.Thm_GlobalTheory_theta_translation_intertwiner_unitary


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker
open ReciprocityTheory.Neutral.Bridge.HCFR Neutral.B1
open Formalism.L2.Host (HChar)
open GlobalTheory.Mem.Col2.JetEx
variable {B : Base} {X : PreX B.toPre}
open Formalism.L2.Th1.H GlobalTheory.ThetaMove GlobalTheory.ThetaMove.SeamMoves
namespace GlobalTheory.Mem.Col2.JetEx
theorem _root_.solution {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (V : Formalism.L2.Ker.Base D cc δ) (hc : StandardLatticesGL3.Crv D cc δ)
    (χ : TaylorLogMetric.IdE D → ℂ) {a b : ℕ} {L : Submodule (𝓞 D.host.E) (Fin a → D.host.E)} {L' : Submodule (𝓞 D.host.E) (Fin b → D.host.E)}
    (hL : StandardLatticesGL3.SD D L) (hL' : StandardLatticesGL3.SD D L') : V.eNat χ a b L L' ∈ TaylorLogMetric.Th D (TaylorLogMetric.tor0 D cc δ) L L' := by
  have s0 := GlobalTheory.VacuumScalar.sd_of_moves (GlobalTheory.VacuumScalar.moves_one D a)
  have s0' := GlobalTheory.VacuumScalar.sd_of_moves (GlobalTheory.VacuumScalar.moves_one D b)
  have h0 := WeilVac.thZero_mem V (GlobalTheory.FourthRootStd.stdOK_of_crv D cc δ V hc) a b
  have h1 := (GlobalTheory.theta_translation_intertwiner_unitary D cc δ hc a b _ _ (Or.inr ⟨_, _, s0, s0', rfl⟩)
    (Or.inr ⟨_, _, hL, s0', rfl⟩) _ h0).2.1
  have h2 := (GlobalTheory.theta_translation_intertwiner_unitary D cc δ hc a b _ _ (Or.inr ⟨_, _, hL, s0', rfl⟩)
    (Or.inr ⟨_, _, hL, hL', rfl⟩) _ h1).2.1
  exact GlobalTheory.InertSign.ThSp_smul (Formalism.L2.Ker.Base.chiFac χ a b L L') h2
end GlobalTheory.Mem.Col2.JetEx
