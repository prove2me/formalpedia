-- Prove2me | solution 1 for UpperTheory.Gal.Seam.sigC_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T20:20:59.259408+00:00
-- url     : https://prove2.me/submissions/54904e0c-6817-4b8e-8e68-fc897e347cad

import Definitions.hex_4d.hex_8a.Def_Development_WeilBound_KatoCoprimality_CoprimePowers_CoprimePowerSubOne_CoprimePowSubOne
import Definitions.hex_8b.hex_29.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_InstIsAdicCompleteOCSpanSingletonSetCast
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_f6.hex_ac.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_CrystallineTowers_SigCEq
import Theorems.hex_66.hex_cd.Thm_GroundTheory_PAdicHodge_continuous_galCp
import Theorems.hex_e3.hex_9c.Thm_GroundTheory_PAdicHodge_galCp_coe
import Theorems.hex_9a.hex_57.Thm_P2M_FrobeniusComplexCoe_Bridge_RingBasics__C_coe_e56a5bd41671
import Theorems.hex_1d.hex_69.Thm_P2M_GlobalTheory_RingBasics__C_coe_8a27c7944a94
import Theorems.hex_b0.hex_70.Thm_P2M_GlobalTheory_RingBasics_norm__C_167436d6efcb
import Theorems.hex_b2.hex_45.Thm_P2M_NormGaloisComplex_Bridge_RingBasics_norm__C_83b385740da8
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace UpperTheory.Gal.Seam
theorem _root_.solution :
    ∀ (l : ℕ) [Fact l.Prime] (g : PadicAlgCl l ≃ₐ[ℚ_[l]] PadicAlgCl l) (y : ℂ_[l]), GaloisFrobeniusFixed.σC g y = Formalism.Per.σC g y := by
  intro l _ g y
  induction y using UniformSpace.Completion.induction_on with
  | hp =>
    exact isClosed_eq (GroundTheory.PAdicHodge.continuous_galCp (GaloisFrobeniusFixed.toBot g))
      (AddMonoidHomClass.isometry_of_norm (Formalism.Per.σC g) (GlobalTheory.RingBasics.norm_σC g)).continuous
  | ih a =>
    rw [GlobalTheory.RingBasics.σC_coe]
    exact GroundTheory.PAdicHodge.galCp_coe (GaloisFrobeniusFixed.toBot g) a
end UpperTheory.Gal.Seam
