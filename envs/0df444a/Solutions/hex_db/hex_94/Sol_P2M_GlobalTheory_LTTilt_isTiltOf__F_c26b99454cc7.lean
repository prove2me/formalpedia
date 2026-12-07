-- Prove2me | solution 1 for P2M_GlobalTheory_LTTilt_isTiltOf__F_c26b99454cc7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:29:29.900032+00:00
-- url     : https://prove2.me/submissions/e8182883-46b1-427b-85e7-bb917a1e2914

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
import Definitions.hex_76.hex_45.Def_GroundTheory_LocalFields_FormalGroups_LubinTateGroup
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_1b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLtOneOfNotIsUnit
import Theorems.hex_8f.hex_61.Thm_GlobalTheory_LTTilt_mem_span_iff_norm
import Theorems.hex_ae.hex_2b.Thm_AdicCoeffGalois_Bridge_AdicMaps_coeff_galois
import Theorems.hex_ce.hex_85.Thm_GlobalTheory_AdicMaps_coeff_galois
import Theorems.hex_a4.hex_a0.Thm_GlobalTheory_RingIface_sigO_coe
import Theorems.hex_ad.hex_9c.Thm_IntegralActionCoe_Bridge_sigO_coe
import Theorems.hex_b0.hex_70.Thm_P2M_GlobalTheory_RingBasics_norm__C_167436d6efcb
import Theorems.hex_b2.hex_45.Thm_P2M_NormGaloisComplex_Bridge_RingBasics_norm__C_83b385740da8


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Ideal
open GlobalTheory GlobalTheory.LTTilt
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped Formalism.Per
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.LTTilt
theorem _root_.solution {f : ℕ} {π : OC l} {x : OCb l} {v : ℕ → OC l} (hx : IsTiltOf f π x v) (g : GQ l) :
    IsTiltOf f π (Per.σF g x) (fun n => Per.σO g (v n)) := by
  intro n
  obtain ⟨y, hy, hyv⟩ := hx n
  refine ⟨Per.σO g y, ?_, ?_⟩
  · exact GlobalTheory.AdicMaps.coeff_galois l g x (f * n) y hy
  · rw [mem_span_iff_norm] at hyv ⊢
    have e : ((Per.σO g y - Per.σO g (v n) : OC l) : ℂ_[l]) = Per.σC g ((y - v n : OC l) : ℂ_[l]) := by
      rw [← map_sub]
      exact GlobalTheory.RingIface.sigO_coe (l := l) g _
    rw [e, GlobalTheory.RingBasics.norm_σC]
    exact hyv
end GlobalTheory.LTTilt
