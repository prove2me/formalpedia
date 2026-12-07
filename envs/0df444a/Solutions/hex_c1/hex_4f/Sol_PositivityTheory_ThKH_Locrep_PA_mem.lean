-- Prove2me | solution 1 for PositivityTheory.ThKH.Locrep.PA_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:31:33.551653+00:00
-- url     : https://prove2.me/submissions/de738ec4-e686-46b5-ae19-f23e26b0388f

import Definitions.hex_5e.hex_62.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_LocrepSB
import Definitions.hex_7b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchrodingerTensorEqLocalOfSupportedAt
import Definitions.hex_4c.hex_28.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_WeilRepresentationThetaEquivariance
import Definitions.hex_34.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaDistributionNonzeroAdmissible
import Definitions.hex_96.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaSumAdmissibility
import Definitions.hex_bc.hex_eb.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_LocrepAd
import Theorems.hex_1b.hex_c9.Thm_PositivityTheory_ThKH_Locrep_PA_pureA
import Theorems.hex_8c.hex_f0.Thm_PositivityTheory_ThKH_Locrep_pureA_mem
import Theorems.hex_96.hex_8b.Thm_PositivityTheory_ThKH_Locrep_PF_mem
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_d6.hex_19.Thm_GlobalTheory_CompanionTheory_ThetaUniq_pureA_mem
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_49.hex_97.Thm_GlobalTheory_EmbChart_atPlace_mul_right
import Theorems.hex_fc.hex_50.Thm_GlobalTheory_EmbChart_evFin_atPlace


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKH PositivityTheory.ThKH.Locrep
open scoped Matrix
open NumberField IsDedekindDomain Filter Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.EmbChart (atPlace evFin_atPlace atPlace_mul_right)
variable {F : Type} [Field F] [NumberField F] {κ : Type} (v : Pl F)
variable [Fintype κ]
namespace PositivityTheory.ThKH.Locrep
theorem _root_.solution {φ : (κ → Fv F v) → ℂ} (hφ : φ ∈ SB _) (y : κ → Fv F v) {Φ : (κ → AF F) → ℂ} (hΦ : Φ ∈ schA F κ) :
    PA v φ y Φ ∈ schA F κ := by
  refine (Submodule.span_le (p := (schA F κ).comap (PA v φ y))).2 ?_ hΦ
  rintro _ ⟨f, g, hg, rfl⟩
  change PA v φ y _ ∈ schA F κ
  rw [PA_pureA]
  exact pureA_mem f (PF_mem v hφ y hg)
end PositivityTheory.ThKH.Locrep
