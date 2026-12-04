-- Prove2me | solution 1 for GlobalTheory.FieldPair.ratRes_iff_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T13:07:09.41392+00:00
-- url     : https://prove2.me/submissions/4227fb7a-5fc6-4ec7-a266-62bcf4f90705

import Mathlib
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_bc.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DominatesIffIsLocalHom
import Theorems.hex_5e.hex_5f.Thm_GlobalTheory_FieldPair_nonUnit_coe_iff
import Theorems.hex_19.hex_f2.Thm_GlobalTheory_IsGradedMap_codRestrict
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FieldPair
variable {k K L : Type} [Field k] [Field K] [Field L]
namespace GlobalTheory.FieldPair
theorem _root_.solution {c : k →+* K} {R : Subring K} [IsLocalRing R] (hc : ∀ a, c a ∈ R) :
    RatRes c R ↔ Function.Surjective ((IsLocalRing.residue R).comp (c.codRestrict R hc)) := by
  constructor
  · intro h x
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective x
    obtain ⟨a, ha⟩ := h x x.2
    refine ⟨a, ?_⟩
    have hn : ¬ IsUnit (x - ⟨c a, hc a⟩ : R) := (nonUnit_coe_iff _).1 ha
    have := (IsLocalRing.residue_eq_zero_iff _).2 ((IsLocalRing.mem_maximalIdeal _).2 hn)
    rw [map_sub, sub_eq_zero] at this
    exact this.symm
  · intro h x hx
    obtain ⟨a, ha⟩ := h (IsLocalRing.residue R ⟨x, hx⟩)
    refine ⟨a, (nonUnit_coe_iff (⟨x, hx⟩ - ⟨c a, hc a⟩ : R)).2 ?_⟩
    have : IsLocalRing.residue R (⟨x, hx⟩ - ⟨c a, hc a⟩) = 0 := by
      rw [map_sub, sub_eq_zero]; exact ha.symm
    exact (IsLocalRing.mem_maximalIdeal _).1 ((IsLocalRing.residue_eq_zero_iff _).1 this)
end GlobalTheory.FieldPair
