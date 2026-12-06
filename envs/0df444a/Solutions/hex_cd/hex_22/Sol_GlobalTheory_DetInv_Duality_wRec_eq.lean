-- Prove2me | solution 1 for GlobalTheory.DetInv.Duality.wRec_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:11:44.215583+00:00
-- url     : https://prove2.me/submissions/93e4d063-24c4-4c13-b665-7a53f220404f

import Mathlib
import Definitions.hex_f4.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LieInj
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_88.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_EpsilonPairingZeta
import Definitions.hex_48.hex_22.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeTateKernel
import Definitions.hex_9e.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsionTowersOfDivisibleGroup
import Definitions.hex_eb.hex_26.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLatBasisHtLatIffSpanEq
import Definitions.hex_43.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SandwichKernelRangeExactStatement
import Definitions.hex_c4.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralFunctionalExtensionStatement
import Definitions.hex_ef.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DatumTieNumberFieldPointStatement
import Definitions.hex_60.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenspacesOfRingHomsIndependent
import Definitions.hex_f5.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntertwinerMapsEigenspaces
import Definitions.hex_ea.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DatumTieLatticeCompatibility
import Theorems.hex_ad.hex_5a.Thm_GlobalTheory_DetInv_Duality_latLie_le_W
import Theorems.hex_77.hex_bf.Thm_GlobalTheory_HTLat_Point_bLie_act
import Theorems.hex_9d.hex_8f.Thm_GlobalTheory_HTLat_Point_wRec_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv GlobalTheory.HTLat GlobalTheory.CompHt GlobalTheory.PDivGroup Matrix TensorProduct NumberField CategoryTheory
open GlobalTheory GlobalTheory.DetInv GlobalTheory.DetInv.Duality
variable {p : ℕ} [Fact p.Prime] {C : Type} [Field C] {v : Valuation C NNReal} {O : Type}
  [CommRing O] [Algebra O C] {Λ : Type} [CommRing Λ] [StarRing Λ] [Algebra ℤ_[p] C]
  [IsAlgClosed C] [CharZero C] (P : Point p v O Λ)
variable [Algebra ℤ_[p] O] [IsScalarTower ℤ_[p] O C]
variable [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O]
  {ε : PreTilt O p} {h : ℕ} {Γ : Type} [CommRing Γ] [Algebra ℤ_[p] Γ] {P} {D : Datum ε h Γ}
  {j : Λ →+* Γ} {φ : P.V ≃ₗ[C] (Fin h → C)}
namespace GlobalTheory.DetInv.Duality
theorem _root_.solution (T : IsTie P D j φ) (hε : IsPrimitiveRoot (root ε).untilt p) (τ : Λ →+* O) :
    P.wRec τ = P.latLie ⊓ (P.eigW τ).restrictScalars O := by
  refine le_antisymm (fun x hx => ?_) ?_
  · have := P.wRec_le τ hx
    exact ⟨this.1, latLie_le_W T hε this.1, this.2⟩
  · rintro _ ⟨⟨x, rfl⟩, -, hx⟩
    refine ⟨⟨x, fun a => T.lieInj ?_⟩, rfl⟩
    rw [P.bLie_act, P.bLie_scale, EigenSplit.mem_eigenSub.1 hx a, RingHom.comp_apply,
      algebraMap_smul]
end GlobalTheory.DetInv.Duality
