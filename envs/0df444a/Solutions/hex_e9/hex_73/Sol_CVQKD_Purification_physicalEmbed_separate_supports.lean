-- Prove2me | solution 1 for CVQKD.Purification.physicalEmbed_separate_supports
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:22:06.060476+00:00
-- url     : https://prove2.me/submissions/73925b80-1cd2-420b-8335-a76ad701e491

import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_b6.hex_e1.Def_CVQKD_Fock_Summability
import Definitions.hex_ef.hex_99.Def_CVQKD_Invariant_PhysicalInterfaces
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_73.hex_fd.Def_CVQKD_Purification_OccupationCutoff
import Definitions.hex_97.hex_09.Def_CVQKD_Purification_PhysicalEmbedding
import Definitions.hex_89.hex_a1.Def_CVQKD_Purification_Vectorization
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors

noncomputable section

section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate Classical TensorProduct
namespace CVQKD.Purification
open CVQKD.Fock CVQKD.Invariant CVQKD.Resolution

private theorem physicalPairKet_abSupport (n K : ℕ) (ab : ABIndex n K × ABIndex n K) :
    abPhotonCutoff n K (physicalPairKet n K ab) = physicalPairKet n K ab := by
  apply lp.ext
  funext d
  simp only [abPhotonCutoff, occupationProjection_apply, physicalPairKet, occupationKet_apply]
  by_cases hd : d = pairedOccupation n ab.1.val ab.2.val
  · subst d
    simp [pairedOccupation_abDegree, ab.1.property]
  · simp [hd]

private theorem physicalPairKet_copySupport (n K : ℕ) (ab : ABIndex n K × ABIndex n K) :
    copyPhotonCutoff n K (physicalPairKet n K ab) = physicalPairKet n K ab := by
  apply lp.ext
  funext d
  simp only [copyPhotonCutoff, occupationProjection_apply, physicalPairKet, occupationKet_apply]
  by_cases hd : d = pairedOccupation n ab.1.val ab.2.val
  · subst d
    simp [pairedOccupation_copyDegree, ab.2.property]
  · simp [hd]
end CVQKD.Purification
end

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate Classical TensorProduct
open CVQKD
open CVQKD.Purification
open CVQKD.Fock CVQKD.Invariant CVQKD.Resolution

theorem solution (n K : ℕ)
    (x : EuclideanSpace ℂ (ABIndex n K × ABIndex n K)) :
    abPhotonCutoff n K (physicalEmbed n K x) = physicalEmbed n K x ∧
    copyPhotonCutoff n K (physicalEmbed n K x) = physicalEmbed n K x := by
  constructor <;> simp only [physicalEmbed_eq_sum, map_sum, map_smul,
    physicalPairKet_abSupport, physicalPairKet_copySupport]
