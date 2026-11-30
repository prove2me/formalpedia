-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_unit_mul_pow_iff_694e4d6f7ce0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:50:56.447212+00:00
-- url     : https://prove2.me/submissions/fce30b69-a3dd-40a4-b49c-63b18e9b584e

import Mathlib
import Definitions.hex_31.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_OneBlockPnPt
import Definitions.hex_d3.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_MemMIdealOverIff
import Definitions.hex_9e.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockEqChartRing
import Definitions.hex_7f.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PPointDegreePos
import Definitions.hex_cf.hex_10.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_MIdealOverOneBlockEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mConeMapOver mIdealOver chartRingOver)
noncomputable section
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω]
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem _root_.solution {R : Subring Ω} {t : Ω} (ht : t ∈ R) (ht0 : t ≠ 0) (hti : t⁻¹ ∈ R) (u : Ω) (d : ℕ) :
    (u * t ^ d ≠ 0 ∧ (u * t ^ d)⁻¹ ∈ R) ↔ (u ≠ 0 ∧ u⁻¹ ∈ R) := by
  have htd : t ^ d ∈ R := pow_mem ht d
  have htdi : (t ^ d)⁻¹ ∈ R := by rw [← inv_pow]; exact pow_mem hti d
  have htd0 : t ^ d ≠ 0 := pow_ne_zero d ht0
  constructor
  · rintro ⟨h0, hi⟩
    refine ⟨left_ne_zero_of_mul h0, ?_⟩
    have hu : u⁻¹ = (u * t ^ d)⁻¹ * t ^ d := by rw [mul_inv, mul_assoc, inv_mul_cancel₀ htd0, mul_one]
    rw [hu]
    exact mul_mem hi htd
  · rintro ⟨h0, hi⟩
    refine ⟨mul_ne_zero h0 htd0, ?_⟩
    rw [mul_inv]
    exact mul_mem hi htdi
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
