-- Prove2me | solution 1 for DirichletBridge.complexSmoothCoreJet_value
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:50:58.938792+00:00
-- url     : https://prove2.me/submissions/27ca60bd-2342-4cf8-b1d5-6a6b6795ffbe

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_dc.hex_d7.Thm_DirichletBridge_inclusion_coreToH01_coeFn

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
theorem _root_.solution (Ω : Set ℂ) (p : ComplexSmoothCorePair Ω) :
    complexInclusion Ω (complexSmoothCoreJet Ω p) =ᵐ[volume.restrict Ω]
      complexCoreFunction Ω p := by
  rw [complexSmoothCoreJet, complexInclusion_assemble]
  filter_upwards [
    Lp.coeFn_add (ofRealL2 Ω (inclusion Ω (coreToH01 Ω p.1)))
      (Complex.I • ofRealL2 Ω (inclusion Ω (coreToH01 Ω p.2))),
    Lp.coeFn_smul Complex.I (ofRealL2 Ω (inclusion Ω (coreToH01 Ω p.2))),
    ofRealL2_coeFn Ω (inclusion Ω (coreToH01 Ω p.1)),
    ofRealL2_coeFn Ω (inclusion Ω (coreToH01 Ω p.2)),
    inclusion_coreToH01_coeFn Ω p.1, inclusion_coreToH01_coeFn Ω p.2]
      with z hadd hsmul hor hoi hu hv
  rw [hadd]
  simp only [Pi.add_apply]
  rw [hsmul]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hor, hoi, hu, hv]
  rfl
end DirichletBridge
