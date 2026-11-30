-- Prove2me | solution 1 for GlobalTheory.ThetaConj.torConj_rhoBar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:43:44.517136+00:00
-- url     : https://prove2.me/submissions/a4fd440d-378c-4851-8e94-dd38e3e5e105

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_64.hex_02.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsIsFundamentalDomainAndQuotMeasureEq
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_ca.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeInvariantsPeriodPairDictionary
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_af.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ConjugateCurveDatumLatticeIsCurveLattice
import Definitions.hex_e5.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegerMapEqHalfOneAddSqrt
import Definitions.hex_9a.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeCovolumePosAndSelfDual
import Definitions.hex_c7.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HermitianPairingRationalValues
import Definitions.hex_68.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaComplexConjugationCompatible
import Theorems.hex_36.hex_dc.Thm_GlobalTheory_ThetaConj_g2_lamBar_eq_conj
import Theorems.hex_0f.hex_2a.Thm_GlobalTheory_ThetaConj_g3_lamBar_eq_conj
import Theorems.hex_c7.hex_84.Thm_GlobalTheory_ThetaConj_exists_periodPair_lamConj
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_71.hex_9a.Thm_GlobalTheory_LatticeInvariants_invariants_dictionary


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory GlobalTheory.ThetaConj
open MeasureTheory
variable {D : D7} {N N' : ℕ}
namespace GlobalTheory.ThetaConj
theorem _root_.solution {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (hc : Crv D cc δ)
    (M : IntermediateField ℚ ℂ) (ρ : M →ₐ[ℚ] ℂ) (hM : DataIn D (tor0 D cc δ) M) :
    torConj D (tor0 D cc δ) M (rhoBar M ρ) = torBar D (torConj D (tor0 D cc δ) M ρ) := by
  obtain ⟨P, hP, a2, a3⟩ := exists_periodPair_lamConj hc M (rhoBar M ρ) hM.2.1 hM.2.2
  obtain ⟨-, -, b2, b3⟩ := exists_periodPair_lamConj hc M ρ hM.2.1 hM.2.2
  have : lamBar (lamConj M ρ (lamOf D cc δ)) = lamConj M (rhoBar M ρ) (lamOf D cc δ) := by
    refine (GlobalTheory.LatticeInvariants.invariants_dictionary P _ hP).2.2.2.2.2.1 _ ?_ ?_
    · rw [g2_lamBar_eq_conj, a2, b2]; rfl
    · rw [g3_lamBar_eq_conj, a3, b3]; rfl
  unfold torConj torBar
  congr 1
  exact this.symm
end GlobalTheory.ThetaConj
