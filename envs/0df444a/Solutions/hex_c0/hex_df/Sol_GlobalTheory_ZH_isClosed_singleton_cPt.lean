-- Prove2me | solution 1 for GlobalTheory.ZH.isClosed_singleton_cPt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T06:55:56.425754+00:00
-- url     : https://prove2.me/submissions/ecf73e53-66ba-4371-a186-e19bb0b919af

import Mathlib
import Definitions.hex_3a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_InducedModelMorphismCompStructureMap
import Definitions.hex_96.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosurePadicInt
import Definitions.hex_9e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsMaximalComapMaximalIdealOO
import Theorems.hex_eb.hex_60.Thm_GlobalTheory_ZH_isMaximal_comap_maximalIdeal_OO
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open GlobalTheory GlobalTheory.ZH
open GlobalTheory.Points IsLocalRing
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.ZH
theorem _root_.solution {X : Scheme.{0}} (y : Sp (OO p) ⟶ X) : IsClosed ({y (cPt p)} : Set X) := by
  rw [← closure_subset_iff_isClosed]
  intro w hw
  have hs : y (cPt p) ⤳ w := specializes_iff_mem_closure.2 hw
  obtain ⟨U, hU, hwU, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := w) trivial
  have hzU : y (cPt p) ∈ U := hs.mem_open U.isOpen hwU
  have hle : ⊤ ≤ y ⁻¹ᵁ U := (le_preimage_iff y U).2 hzU
  have key : ∀ f : Γ(X, U), y (cPt p) ∈ X.basicOpen f ↔
      f ∉ (maximalIdeal (OO p)).comap (valMap y U hle).hom := fun f => by
    rw [Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff, not_not, ← le_preimage_iff,
      le_preimage_basicOpen_iff y hle, valR_eq y U hle]
  have hm := isMaximal_comap_maximalIdeal_OO (valMap y U hle).hom
  refine (Specializes.antisymm ?_ hs).eq
  rw [specializes_iff_forall_open]
  intro V hV hzV
  obtain ⟨f, hfV, hzf⟩ := hU.exists_basicOpen_le (V := ⟨V, hV⟩) ⟨_, hzV⟩ hzU
  refine hfV ?_
  obtain ⟨g, c, hc, e⟩ := hm.exists_inv ((key f).1 hzf)
  have hwc : w ∉ X.basicOpen c := fun h => (key c).1 (hs.mem_open (X.basicOpen c).isOpen h) hc
  rw [X.mem_basicOpen _ _ hwU] at hwc
  show w ∈ X.basicOpen f
  rw [X.mem_basicOpen _ _ hwU]
  have e' := congrArg (X.presheaf.germ U w hwU).hom e
  rw [map_add, map_mul, map_one] at e'
  rcases isUnit_or_isUnit_of_add_one e' with h | h
  · exact isUnit_of_mul_isUnit_right h
  · exact absurd h hwc
end GlobalTheory.ZH
