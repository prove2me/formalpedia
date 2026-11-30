-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.AddBlock.mem_chartOpen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:23:16.902187+00:00
-- url     : https://prove2.me/submissions/3e1d59bb-6a77-4e72-8e05-2bac4aa12942

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_d7.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Metric
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_0b.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordsProductRefinement
import Theorems.hex_36.hex_05.Thm_GlobalTheory_CompanionTheory_Ar_AddBlock_val_mem
import Theorems.hex_d9.hex_a3.Thm_GlobalTheory_CompanionTheory_Ar_AddBlock_mem_basicOpen_iff
import Theorems.hex_7f.hex_9e.Thm_GlobalTheory_CompanionTheory_Ar_AddBlock_exists_common_den
import Theorems.hex_2a.hex_5b.Thm_GlobalTheory_CompanionTheory_Ar_AddBlock_chartOpen_le
import Theorems.hex_3d.hex_47.Thm_GlobalTheory_CompanionTheory_Ar_AddBlock_basicOpen_le_chartOpen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.AddBlock
open TopologicalSpace Opposite
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X)
variable {ξ}
variable {κ' : Type} (U : X.Opens) (hξ : genPt ξ ∈ U) (s : κ' → Ω) (i : κ')
variable {U hξ s i}
namespace GlobalTheory.CompanionTheory.Ar.AddBlock
theorem _root_.solution [Finite κ'] (hgen : IsCptGen ξ) (hU : IsAffineOpen U)
    (hcl : ∀ q ∈ U, genPt ξ ⤳ q) (hsi : s i ≠ 0) (q : X) :
    q ∈ chartOpen U hξ s i ↔ q ∈ U ∧ ∃ h : genPt ξ ⤳ q, InChart ξ s i ⟨q, h⟩ := by
  constructor
  · intro hq
    have hqU := chartOpen_le hq
    refine ⟨hqU, hcl q hqU, hsi, fun j => ?_⟩
    obtain ⟨⟨g, hg⟩, hqg⟩ := Opens.mem_iSup.1 hq
    obtain ⟨h0, -, hinv⟩ := (mem_basicOpen_iff hgen U hξ g ⟨q, hcl q hqU⟩ hqU).1 hqg
    obtain ⟨f, hf⟩ := hg j
    have e : s j / s i = (val ξ U hξ g)⁻¹ * val ξ U hξ f := by
      rw [← hf]; field_simp
    rw [e]
    exact mul_mem hinv (val_mem ξ U hξ ⟨q, hcl q hqU⟩ hqU f)
  · rintro ⟨hqU, h, -, hreg⟩
    obtain ⟨g, hg, hd⟩ := exists_common_den hU hξ ⟨q, h⟩ hqU (fun j => s j / s i) hreg
    exact basicOpen_le_chartOpen (g := g) hd hg
end GlobalTheory.CompanionTheory.Ar.AddBlock
