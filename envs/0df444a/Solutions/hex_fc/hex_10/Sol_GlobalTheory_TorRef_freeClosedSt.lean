-- Prove2me | solution 1 for GlobalTheory.TorRef.freeClosedSt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T12:49:01.62626+00:00
-- url     : https://prove2.me/submissions/f4a493c0-4301-48fb-817d-d63c3f40f237

import Mathlib
import Definitions.hex_3f.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SvalUpSec
import Definitions.hex_72.hex_08.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UniformizationSectionExpansionStatement
import Definitions.hex_0f.hex_77.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFineSectionFamiliesStatement
import Definitions.hex_f6.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExpansionIndependentSectionsStatement
import Definitions.hex_c1.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExpansionConstantTermIndependentStatement
import Definitions.hex_a9.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FreeClosedHolds
import Theorems.hex_1a.hex_65.Thm_GlobalTheory_T_exists_fine_section_families
import Theorems.hex_ae.hex_21.Thm_GlobalTheory_T_expansion_constant_term_independent
import Theorems.hex_16.hex_4f.Thm_GlobalTheory_T_expansion_independent_sections
import Theorems.hex_5d.hex_d3.Thm_GlobalTheory_T_uniformization_section_expansion


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.LN GlobalTheory.TorRef GlobalTheory.IntegralCombination
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TorRef
namespace GlobalTheory.TorRef
theorem _root_.solution : FreeClosedSt := by
  intro E _ _ _ H R _ _ _ t P N hR hN hF
  obtain ⟨n, Φ, f, hfΦ, hli, hsp, hcl⟩ := GlobalTheory.T.exists_fine_section_families R hR P.D P.A t.G t.semi P.U N hN hF
  choose σ hσ using fun i => GlobalTheory.T.uniformization_section_expansion R hR P.D P.A t.G t.semi P.U N hN (Φ i) (f i) (hfΦ i)
  have hb := GlobalTheory.T.expansion_independent_sections R hR P.D P.A t.G t.semi P.U N hN n σ Φ f (fun i e => hσ i e) hfΦ hli hsp
  have hi := GlobalTheory.T.expansion_constant_term_independent R hR P.D P.A t.G t.semi P.U N hN n σ f (fun i => hσ i 0) hcl
  rw [← P.bundle]
  exact ⟨n, fun i => upSec t.G (σ i), hb, hi⟩
end GlobalTheory.TorRef
