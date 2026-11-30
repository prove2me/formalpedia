-- Prove2me | solution 1 for LateralTheory.E.H2CurveOrder.KummerH0Surjection.etale_units_degree_zero_cohomology_of_natural_iso_and_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:42:54.61213+00:00
-- url     : https://prove2.me/submissions/abf53c07-4198-4c55-8396-45e5eaa86e8b

import Definitions.hex_16.hex_5d.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumSeqPf
import Definitions.hex_19.hex_f0.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_KummerH0Surjection
import Theorems.hex_d4.hex_af.Thm_LateralTheory_E_H2CurveOrder_KummerH0Surjection_pow_unitsToSec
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
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4 LateralTheory.E.H2CurveOrder.LeafKumSeqPf
open CochainComplex CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.H2CurveOrder LateralTheory.E.H2CurveOrder.KummerH0Surjection
namespace LateralTheory.E.H2CurveOrder.KummerH0Surjection
theorem _root_.solution (hN : EtaleDegreeZeroCohomologyNaturallyIsoToSections) (hS : LeafGmSecSurj) : EtaleUnitsDegreeZeroCohomologySurjectiveFromRingUnits := by
  intro hy q _ B _
  obtain ⟨e, he⟩ := hN hy
  let ψ : Bˣ →* (Γ(Spec (CommRingCat.of B), ⊤))ˣ :=
    Units.map (Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom.toMonoidHom
  have hψ : Function.Surjective ψ := by
    intro v
    refine ⟨Units.map (Scheme.ΓSpecIso (CommRingCat.of B)).hom.hom.toMonoidHom v, ?_⟩
    ext
    simp [ψ]
  let u : Additive Bˣ →+ H ℤ (sp B) Gm 0 :=
    ((e Gm (Spec (CommRingCat.of B))).toAddMonoidHom.comp (unitsToSec _)).comp (MonoidHom.toAdditive ψ)
  refine ⟨u, ?_, ?_⟩
  · intro y
    obtain ⟨s, rfl⟩ := (e Gm (Spec (CommRingCat.of B))).surjective y
    obtain ⟨v, rfl⟩ := hS B s
    obtain ⟨w, hw⟩ := hψ (Additive.toMul v)
    exact ⟨Additive.ofMul w, by simp [u, hw]⟩
  · intro x
    simp only [u, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
    rw [he, pow_unitsToSec, ← map_nsmul (MonoidHom.toAdditive ψ)]
end LateralTheory.E.H2CurveOrder.KummerH0Surjection
