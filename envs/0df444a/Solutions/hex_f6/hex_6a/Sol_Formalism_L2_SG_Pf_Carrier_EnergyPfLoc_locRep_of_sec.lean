-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Carrier.EnergyPfLoc.locRep_of_sec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:24:47.786381+00:00
-- url     : https://prove2.me/submissions/c88ae8b0-619e-4918-9c3d-a364e5855f89

import Mathlib
import Definitions.hex_62.hex_02.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierEnergyPf
import Definitions.hex_00.hex_37.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_HermitianZZEqNeg
import Definitions.hex_08.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierEnergyPfLoc
import Theorems.hex_f5.hex_50.Thm_Formalism_L2_SG_Pf_Carrier_EnergyPfLoc_hilbertSchmidt_sq_nonneg
import Theorems.hex_fa.hex_d8.Thm_Formalism_L2_SG_Pf_Carrier_EnergyPfLoc_hilbertSchmidt_double_coset_invariant
import Theorems.hex_44.hex_91.Thm_Formalism_L2_SG_Pf_Carrier_EnergyPfLoc_jvX_meas
import Theorems.hex_b7.hex_00.Thm_Formalism_L2_SG_RealObj_InfCut_UnitaryIsometries_diagDC_pair
import Theorems.hex_75.hex_9b.Thm_Formalism_L2_SG_RealObj_InfCut_UnitaryIsometries_hJ_rvX
import Theorems.hex_a3.hex_c8.Thm_Formalism_L2_SG_RealObj_InfCut_UnitaryIsometries_hermitian_z_z_eq_neg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped InnerProductSpace ComplexConjugate ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.Carrier.EnergyPfLoc
open Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.EnergyCut Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.Carrier.EnergyPf
open Formalism.L2.SG.HidaSetting
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.Pf.Carrier.EnergyPfLoc
theorem _root_.solution (hS : StepSecX) {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (u u' : D.what₂.Word) :
    ∃ L, LocRep X u u' L := by
  classical
  choose h hm hsec using hS D X u u'
  refine ⟨fun v cv => hs2 (JvX X u u' v (h v cv)),
    ⟨fun v => ⟨(jvX_meas X u u' v).comp (hm v), fun cv => hilbertSchmidt_sq_nonneg _⟩, ?_⟩⟩
  intro c hc v
  have hex : ∃ γ, HasDiag X u u' 1 c γ := ⟨fun w => h w (c w), fun w => hsec w (c w) (hc w)⟩
  have hh : HasDiag X u u' 1 c (hOf X u u' 1 c) := by
    unfold hOf; rw [dif_pos hex]; exact hex.choose_spec
  have hee : ∀ a b, hJ (X.B.I.ε v) (rv X.B.I v (X.eR a)) (rv X.B.I v (X.eR b)) = 0 := fun a b => by
    rw [show X.eR a = X.crd (X.eX a) from rfl, show X.eR b = X.crd (X.eX b) from rfl,
      Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries.hJ_rvX, X.ee, map_zero]
  have hez : ∀ (w : D.what₂.Word) a, hJ (X.B.I.ε v) (rv X.B.I v (X.eR a)) (rv X.B.I v (X.zR w)) = 0 :=
    fun w a => by
      rw [show X.eR a = X.crd (X.eX a) from rfl, show X.zR w = X.crd (X.zu w) from rfl,
        Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries.hJ_rvX, (X.zu_orth w a).1, map_zero]
  obtain ⟨s, s', hs, hs', heq⟩ := Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries.diagDC_pair (X.B.I.ε v) 1 _ _ _ (Tw u) (Tw u')
    hee (hez u) (hez u') (Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries.hermitian_z_z_eq_neg X v u) (Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries.hermitian_z_z_eq_neg X v u')
    (c v) (hc v).1 (hc v).2 (h v (c v)) ((hOf X u u' 1 c) v) (hsec v (c v) (hc v)) (hh v)
  show hs2 (JvX X u u' v ((hOf X u u' 1 c) v)) = hs2 (JvX X u u' v (h v (c v)))
  rw [heq]
  exact hilbertSchmidt_double_coset_invariant X u u' v _ s s' hs hs'
end Formalism.L2.SG.Pf.Carrier.EnergyPfLoc
