-- Prove2me | solution 1 for DirichletBridge.complexSmoothCoreJet_gradient
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:51:03.196715+00:00
-- url     : https://prove2.me/submissions/34409ecc-e5fb-4378-bd43-18c085818ca7

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_ac.hex_2e.Thm_DirichletBridge_complexCoreFunction_fderiv
public import Theorems.hex_29.hex_f8.Thm_DirichletBridge_domainGradient_coreToH01_coeFn

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
noncomputable section
open scoped Topology
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open DirichletBridge
open MeasureTheory Set Topology
open scoped InnerProductSpace
namespace DirichletBridge
theorem _root_.solution (Ω : Set ℂ) (p : ComplexSmoothCorePair Ω)
    (i : Fin 2) :
    complexGradient Ω i (complexSmoothCoreJet Ω p) =ᵐ[volume.restrict Ω]
      fun z => fderiv ℝ (complexCoreFunction Ω p) z (direction i) := by
  rw [complexSmoothCoreJet, complexGradient_assemble]
  filter_upwards [
    Lp.coeFn_add (ofRealL2 Ω (domainGradient Ω i (coreToH01 Ω p.1)))
      (Complex.I • ofRealL2 Ω (domainGradient Ω i (coreToH01 Ω p.2))),
    Lp.coeFn_smul Complex.I (ofRealL2 Ω (domainGradient Ω i (coreToH01 Ω p.2))),
    ofRealL2_coeFn Ω (domainGradient Ω i (coreToH01 Ω p.1)),
    ofRealL2_coeFn Ω (domainGradient Ω i (coreToH01 Ω p.2)),
    domainGradient_coreToH01_coeFn Ω i p.1, domainGradient_coreToH01_coeFn Ω i p.2]
      with z hadd hsmul hor hoi hu hv
  rw [hadd]
  simp only [Pi.add_apply]
  rw [hsmul]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hor, hoi, hu, hv]
  exact (complexCoreFunction_fderiv Ω p z (direction i)).symm
end DirichletBridge
