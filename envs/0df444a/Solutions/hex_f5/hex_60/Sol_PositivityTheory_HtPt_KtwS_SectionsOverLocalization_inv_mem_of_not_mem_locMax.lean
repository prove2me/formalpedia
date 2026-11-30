-- Prove2me | solution 1 for PositivityTheory.HtPt.KtwS.SectionsOverLocalization.inv_mem_of_not_mem_locMax
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:22:52.320113+00:00
-- url     : https://prove2.me/submissions/54753d93-3f2c-4efb-b93b-6b8977921827

import Mathlib
import Definitions.hex_79.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsLastRest
import Definitions.hex_23.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsSumEqOneOfMulEqOne
import Definitions.hex_e2.hex_3b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PGraphClosedLocal
import Definitions.hex_e7.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PAmpleAffineGen
import Definitions.hex_5a.hex_8c.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ExistsAmpleBaseLocalizationEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.KtwS PositivityTheory.HtPt.KtwS.SectionsOverLocalization
open GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver)
noncomputable section
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω]
namespace PositivityTheory.HtPt.KtwS.SectionsOverLocalization
theorem _root_.solution {A : Subalgebra S Ω} {p : Ideal A} [hp : p.IsPrime] {z : locAlg A p}
    (hz : z ∉ locMax A p) : (z : Ω) ≠ 0 ∧ (z : Ω)⁻¹ ∈ IndefiniteRowSideFullHecke.Kleiman2.locIn A p := by
  obtain ⟨u, v, hv, huv⟩ := (mem_locIn_iff A p z).mp z.2
  have hu : u ∉ p := fun hu => hz ⟨u, v, hu, hv, huv⟩
  refine ⟨?_, ?_⟩
  · rw [huv]
    exact div_ne_zero (coe_ne_zero_of_not_mem_ideal hu) (coe_ne_zero_of_not_mem_ideal hv)
  · rw [huv, inv_div]
    exact Subring.subset_closure ⟨v, u, hu, rfl⟩
end PositivityTheory.HtPt.KtwS.SectionsOverLocalization
