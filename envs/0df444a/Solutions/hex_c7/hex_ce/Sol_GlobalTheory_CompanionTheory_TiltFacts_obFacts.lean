-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TiltFacts.obFacts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T21:05:14.868064+00:00
-- url     : https://prove2.me/submissions/fafcde0b-371c-4fc8-b4ad-d860f89fc30b

import Mathlib
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_72.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_ObFacts
import Definitions.hex_5c.hex_c6.Def_GroundTheory_PAdicHodge_BStPeriod
import Definitions.hex_e0.hex_36.Def_GroundTheory_PAdicHodge_KerTheta
import Definitions.hex_cd.hex_07.Def_GroundTheory_PAdicHodge_TiltValuation
import Definitions.hex_5e.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralRingFacts
import Theorems.hex_ae.hex_84.Thm_GlobalTheory_CompanionTheory_TiltFacts_isDomain_ob
import Theorems.hex_aa.hex_cf.Thm_GlobalTheory_CompanionTheory_TiltFacts_exists_dvd_pFlat_pow
import Theorems.hex_43.hex_73.Thm_GlobalTheory_CompanionTheory_TiltFacts_exists_rt_dvd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.PAlg
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TiltFacts
variable (l : ℕ) [Fact l.Prime]
namespace GlobalTheory.CompanionTheory.TiltFacts
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime], CrystallineSemistableComparison.D.ObFacts l := by
  intro l _
  haveI := isDomain_ob l
  refine ⟨inferInstance, ?_, exists_dvd_pFlat_pow l, exists_rt_dvd l⟩
  refine (ValuationRing.iff_dvd_total).2 ⟨fun a b => ?_⟩
  rcases le_total ‖a‖ ‖b‖ with h | h
  · exact Or.inr (preTilt_dvd_iff_norm_le.2 h)
  · exact Or.inl (preTilt_dvd_iff_norm_le.2 h)
end GlobalTheory.CompanionTheory.TiltFacts
