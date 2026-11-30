-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NefAddBlock_isMultiProjPrime_comap_red_24f63fa33d2a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T22:59:04.167205+00:00
-- url     : https://prove2.me/submissions/e5200d2e-40ee-4763-8e43-916eb74e5380

import Mathlib
import Definitions.hex_83.hex_8b.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_StatementsGluing
import Definitions.hex_ec.hex_8a.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_GeoNum
import Definitions.hex_8e.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PContractRelDimLe
import Definitions.hex_78.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PGeoNumCut
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_51.hex_56.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_IsMultiHomogIdealChain
import Definitions.hex_6f.hex_53.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PNefAddBlock
import Theorems.hex_95.hex_7c.Thm_P2M_GroundTheory_Heights__Heights_NefAddBlock_red_component_b9a6f718cdba
import Theorems.hex_f1.hex_c6.Thm_P2M_GroundTheory_Heights__Heights_Bridge_GeoNum_isRelevant_comap_iff_ac54f202c1a1
import Theorems.hex_f1.hex_c3.Thm_P2M_GroundTheory_Heights__Heights_Bridge_isMultiHomogIdeal_iff_08bad36ad538


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial ReciprocityTheory.ChartRestriction.G
open GroundTheory.Heights₂.Heights.NefAddBlock
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable (p : ℕ) [Fact p.Prime]
namespace GroundTheory.Heights₂.Heights.NefAddBlock
theorem _root_.solution {Q : Ideal (NumbersDVR.MRing ι (ZMod p))}
    (hQ : NumbersDVR.IsMultiProjPrime Q) :
    Geo.IsMultiProjPrime (Q.comap (Bridge.GeoNum.red p)) := by
  have := hQ.isPrime
  refine ⟨Ideal.comap_isPrime _ _, ?_, (Bridge.GeoNum.isRelevant_comap_iff p Q).mpr hQ.relevant⟩
  rw [← Bridge.isMultiHomogIdeal_iff]
  intro f hf b
  rw [Ideal.mem_comap, red_component]
  exact hQ.multiHomog _ hf b
end GroundTheory.Heights₂.Heights.NefAddBlock
