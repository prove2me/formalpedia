-- Prove2me | solution 1 for GlobalTheory.MomT.FromComb.eNat_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:27:31.071418+00:00
-- url     : https://prove2.me/submissions/a0721628-7e48-4207-8ed4-d6d2a57969c5

import Mathlib
import Definitions.hex_83.hex_14.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_JetMomEquiv
import Definitions.hex_03.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_VacuumEntireAndNormalizedJetsAlgebraic
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAll
import Definitions.hex_69.hex_79.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WopAddLattice
import Definitions.hex_95.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsCoprimeMulIntegral
import Definitions.hex_ad.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsRatNear
import Definitions.hex_64.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsContinuousCharacter
import Definitions.hex_e4.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_AlgEntireTranslate
import Definitions.hex_63.hex_77.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsTraceOne
import Definitions.hex_3f.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_MomentCombSplitting
import Definitions.hex_47.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAllOfJetMomR
import Theorems.hex_1b.hex_0e.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IO_Iop_mem_ThSp
import Theorems.hex_e6.hex_9f.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IO_U_smul
import Theorems.hex_2d.hex_75.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IO_semiChar_of_HfInt
import Theorems.hex_79.hex_7b.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_hermitian_form_integral_values
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_b5.hex_48.Thm_GlobalTheory_FourthRootStd_delta_ne_zero
import Theorems.hex_ae.hex_ed.Thm_GlobalTheory_FourthRootStd_stdL_isSD
import Theorems.hex_7b.hex_ce.Thm_GlobalTheory_FourthRootStd_stdOK
import Theorems.hex_23.hex_7c.Thm_GlobalTheory_Mem_Col2_WeilVac_thZero_mem
import Theorems.hex_30.hex_f3.Thm_GlobalTheory_NormalisedTranslate_delta_ne_zero
import Theorems.hex_ce.hex_dc.Thm_GlobalTheory_ProdThetaConj_ConjPair_const_mul
import Theorems.hex_8b.hex_46.Thm_GlobalTheory_ThetaAlgebraic_Good_const_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.ParabolicPointMembership GlobalTheory.PlaceComponents GlobalTheory.QuadSubfield
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
open GlobalTheory GlobalTheory.MomT GlobalTheory.MomT.FromComb
variable {D : D7} {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p])
variable {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} {N N' : ℕ} {L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)}
  {L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)}
namespace GlobalTheory.MomT.FromComb
theorem _root_.solution (B : Base D cc δ) (χ : IdE D → ℂ) (hcc : IsCurveIdeal D cc) (hδ : IsDiscriminantTwelfthRootOfIdealLattice D cc δ) (hA : admitted D N N' L L') :
    B.eNat χ N N' L L' ∈ ThSp D (tor0 D cc δ) (La D (tor0 D cc δ) L L') := by
  have h0 := GlobalTheory.NormalisedTranslate.delta_ne_zero B
  have h1 : B.thMoved N N' L L' ∈ ThSp D (tor0 D cc δ) (La D (tor0 D cc δ) L L') :=
    IO.Iop_mem_ThSp _ (IO.semiChar_of_HfInt _ (hermitian_form_integral_values D cc hcc δ hδ h0 N N' L L' hA))
      (IO.Iop_mem_ThSp _ (IO.semiChar_of_HfInt _ (hermitian_form_integral_values D cc hcc δ hδ h0 N N' L _
        ⟨hA.1, hA.2.1, hA.2.2.1, GlobalTheory.FourthRootStd.stdL_isSD D N'⟩))
        (GlobalTheory.Mem.Col2.WeilVac.thZero_mem B (GlobalTheory.FourthRootStd.stdOK B hcc hδ) N N'))
  refine ⟨h1.1.const_mul _, fun x hx z => ?_⟩
  change _ * U D _ x (fun w => _ * B.thMoved N N' L L' w) z = _ * B.thMoved N N' L L' z
  rw [IO.U_smul, mul_left_comm, h1.2 x hx z]
end GlobalTheory.MomT.FromComb
