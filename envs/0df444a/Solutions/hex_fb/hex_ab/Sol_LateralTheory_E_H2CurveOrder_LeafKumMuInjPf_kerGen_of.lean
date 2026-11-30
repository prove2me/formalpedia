-- Prove2me | solution 1 for LateralTheory.E.H2CurveOrder.LeafKumMuInjPf.kerGen_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T21:34:40.419281+00:00
-- url     : https://prove2.me/submissions/06f68e03-edc3-47eb-980a-e2d547c1b3a8

import Definitions.hex_ca.hex_a4.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuUnitsPf
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_5d.hex_de.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuInjPf
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4
open LateralTheory LateralTheory.E LateralTheory.E.H2CurveOrder LateralTheory.E.H2CurveOrder.LeafKumMuInjPf
namespace LateralTheory.E.H2CurveOrder.LeafKumMuInjPf
theorem _root_.solution (hG : GmSep) (hA : CycPow) (hE : EmptySec) : KerGen := by
  intro q _ κ hg V ζ c h
  obtain ⟨u, hu, hc⟩ := hA q _ ζ
  let t : Sec ((restr (Int.castRingHom (ZMod q))).obj (tw q 1)) V := twGen 1 ζ
  have h2 : (κ.hom.app (op V)).hom (c • t) = 0 := h
  rw [map_nsmul] at h2
  have hgt : (κ.hom.app (op V)).hom t = _ := hg V ζ u hu
  rw [hgt] at h2
  have h3 : (ofRings.sec unitsF V ⟨Additive.ofMul (u ^ c)⟩ : Sec Gm V) = 0 := by
    have e : (ofRings.sec unitsF V ⟨Additive.ofMul (u ^ c)⟩ : Sec Gm V) = c • ofRings.sec unitsF V ⟨Additive.ofMul u⟩ := by
      unfold ofRings.sec
      have ex : (⟨Additive.ofMul (u ^ c)⟩ : ↑((Scheme.Γ ⋙ unitsF).obj (op V))) =
          c • (⟨Additive.ofMul u⟩ : ↑((Scheme.Γ ⋙ unitsF).obj (op V))) := by
        first | rfl | (apply ULift.ext; simp [ofMul_pow]) | (apply ULift.ext; rfl)
      erw [ex]
      exact map_nsmul _ _ _
    rw [e]
    exact h2
  rcases hc c (hG V _ h3) with ⟨k, rfl⟩ | hs
  · rw [mul_comm, mul_nsmul]
    have : ∀ x : Sec (tw q 1) V, q • x = 0 := fun x => by
      rw [← Nat.cast_smul_eq_nsmul (ULift.{1} (ZMod q))]
      have : ((q : ℕ) : ULift.{1} (ZMod q)) = 0 := ULift.ext _ _ (by simp)
      rw [this, zero_smul]
    exact this _
  · exact hE _ _ V hs _
end LateralTheory.E.H2CurveOrder.LeafKumMuInjPf
