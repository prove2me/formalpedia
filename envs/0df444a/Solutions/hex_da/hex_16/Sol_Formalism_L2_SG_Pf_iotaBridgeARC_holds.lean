-- Prove2me | solution 1 for Formalism.L2.SG.Pf.iotaBridgeARC_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:04:41.074555+00:00
-- url     : https://prove2.me/submissions/64277d9d-bb0e-4a9b-9dd1-b4cf6eedbfde

import Mathlib
import Definitions.hex_02.hex_95.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_BridgeRat
import Definitions.hex_37.hex_1c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IotaBridgeHalves
import Definitions.hex_8c.hex_e3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_BridgeAR
import Theorems.hex_d1.hex_c9.Thm_Formalism_L2_SG_Pf_BridgeAR_Z_of_coprime
import Theorems.hex_03.hex_c0.Thm_Formalism_L2_SG_Full_Full_frameTie
import Theorems.hex_18.hex_14.Thm_Formalism_L2_SG_NormCut_Z_hA_mL
import Theorems.hex_6e.hex_29.Thm_Formalism_L2_SG_NormCut_fixes_inv
import Theorems.hex_d7.hex_e1.Thm_Formalism_L2_SG_NormCut_fixes_mul
import Theorems.hex_d8.hex_3a.Thm_Formalism_L2_SG_Pf_BridgeAd_adFull_of_adTriv
import Theorems.hex_8e.hex_ed.Thm_Formalism_L2_SG_Pf_BridgeRat_hA_hat
import Theorems.hex_4a.hex_a0.Thm_Formalism_L2_SG_Pf_BridgeRat_hat_ratLink
import Theorems.hex_2e.hex_dc.Thm_Formalism_L2_SG_Pf_BridgeRat_hat_sub
import Theorems.hex_eb.hex_8f.Thm_Formalism_L2_SG_Pf_BridgeRat_ratFromAd
import Theorems.hex_38.hex_7d.Thm_Formalism_L2_SG_Pf_unitaryCongruence_hA_int
import Theorems.hex_d9.hex_34.Thm_Formalism_L2_SG_Pf_unitaryCongruence_hA_smul_left
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate TensorProduct
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Matrix Formalism.L2.SG.TermOp Formalism.L2.SG.HidaSetting
  Formalism.L2.SG.Pf.unitaryCongruence Formalism.L2.SG.NormCut Formalism.L2.SG.Pf.BridgeRat
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open Formalism.L2.SG.Pf.BridgeAR
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.Pf
theorem _root_.solution : IotaBridgeARC := by
  intro D X Y u Λ hΛ β b hb hK hN hT x hx
  set A : X.B.I.Gf := ((Y.cs u).h ((Y.cs u).base Λ) : X.B.I.Gf) * X.xu u with hAdef
  have hbl : (Y.cs u).lamOf ((Y.cs u).base Λ) = Λ := (Y.cs u).base_lam Λ hΛ
  have hlat : ∀ y, y ∈ Λ ↔ hat X A y ∈ X.B.I.Lf := fun y => by
    have := (Y.cs u).lat_eq ((Y.cs u).base Λ) y
    rw [hbl] at this
    exact this
  have hfixE : ∀ a, hat X A (X.eX a) = incl X.B.I (X.crd (X.eX a)) := fun a => by
    unfold hat
    exact fixes_inv X (fixes_mul X (((Y.cs u).h ((Y.cs u).base Λ)).2 _ (Or.inl (Or.inl ⟨a, rfl⟩)))
      ((X.xu_fix u a).1))
  have hTF : ∀ a, (X.Fu u).e a = X.eX a := (Formalism.L2.SG.Full.Full.frameTie (X := X) u u).1
  have hFC : IsFixedConv Λ (gS D) (lf D (X.Fu u)) := ((Y.rowsOK u).1 Λ hΛ).2.1.2.2.2
  refine ratFromAd X A hlat hfixE hFC hTF ?_
  rw [hat_sub, hat_ratLink X A hb, show X.B.I.fmat (A⁻¹ * b.2 * A) *ᵥ hat X A x - hat X A x =
    (X.B.I.fmat (A⁻¹ * b.2 * A) - 1) *ᵥ hat X A x by rw [Matrix.sub_mulVec, Matrix.one_mulVec]]
  have hxΛ : x ∈ Λ := hx.1
  have hw : hat X A x ∈ X.B.I.Lf := (hlat x).1 hxΛ
  refine Formalism.L2.SG.Pf.BridgeAd.adFull_of_adTriv Y.TR hK hN hT hw (fun a => ?_)

  have hxo : x ∈ orth (VS D) (Xsp (lf D (X.Fu u))) := hx.2
  have h0 : (VS D).hT (X.eX a) x = 0 := by
    have hmem : X.eX a ∈ Xsp (lf D (X.Fu u)) := by
      rw [← hTF a]
      exact Submodule.subset_span ⟨a, rfl⟩
    have := (Submodule.mem_iInf _).1 hxo (X.eX a)
    exact (Submodule.mem_iInf _).1 this hmem
  have hE0 : hA X.B.I (incl X.B.I (X.crd (X.eX a))) (hat X A x) = 0 := by
    rw [← hfixE a, hA_hat, h0, map_zero, map_zero]
  obtain ⟨c, hc, hcd⟩ := (X.basisApprox a).1
  have hint : hA X.B.I (X.e0 a) (hat X A x) ∈ IntAf X.B.I.F X.B.I.E := hA_int X.B.I (X.vectorsInLattice.1 a).1 hw
  refine Z_of_coprime X hint hc ?_
  have e : (c : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) * hA X.B.I (X.e0 a) (hat X A x) =
      hA X.B.I ((c : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) • (X.e0 a - incl X.B.I (X.crd (X.eX a)))) (hat X A x) := by
    rw [hA_smul_left, hA_sub_left, hE0, sub_zero, map_natCast]
  rw [e]
  exact Z_hA_mL X hcd hw
end Formalism.L2.SG.Pf
