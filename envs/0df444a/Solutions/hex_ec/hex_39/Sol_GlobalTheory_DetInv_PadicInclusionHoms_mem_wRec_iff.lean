-- Prove2me | solution 1 for GlobalTheory.DetInv.PadicInclusionHoms.mem_wRec_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:23:20.627103+00:00
-- url     : https://prove2.me/submissions/43ab48a9-d7c4-4283-bd84-5f39c27cc289

import Mathlib
import Definitions.hex_f4.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LieInj
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_88.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_EpsilonPairingZeta
import Definitions.hex_48.hex_22.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeTateKernel
import Definitions.hex_9e.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsionTowersOfDivisibleGroup
import Definitions.hex_eb.hex_26.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLatBasisHtLatIffSpanEq
import Definitions.hex_0a.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicRingHomEqCanonical
import Definitions.hex_17.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieRankEqFinrankEigenInter
import Definitions.hex_e5.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SandwichDatumScalarAction
import Definitions.hex_fa.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SandwichKernelRangeExact
import Definitions.hex_3a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DatumTieNumberFieldPoint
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
open GlobalTheory GlobalTheory.DetInv GlobalTheory.DetInv.PadicInclusionHoms
variable {p : ℕ} [Fact p.Prime] {C : Type} [Field C] [IsAlgClosed C] [CharZero C]
  {v : Valuation C NNReal} {O : Type} [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (Ideal.span {(p : O)}) O] [Algebra ℤ_[p] O] [Algebra ℤ_[p] C]
  [IsScalarTower ℤ_[p] O C] {Λ : Type} [CommRing Λ] [StarRing Λ] {P : Point p v O Λ}
  {ε : PreTilt O p} {h : ℕ} {D : Datum ε h (ℤ_[p] ⊗[ℤ] Λ)} {φ : P.V ≃ₗ[C] (Fin h → C)}
namespace GlobalTheory.DetInv.PadicInclusionHoms
theorem _root_.solution (hb : Function.Injective P.bLie) (τ : Λ →+* O) (x : P.V) :
    x ∈ P.wRec τ ↔ x ∈ P.latLie ∧ x ∈ P.eigV τ := by
  refine ⟨fun hx => P.wRec_le τ hx, ?_⟩
  rintro ⟨⟨y, rfl⟩, hy⟩
  refine ⟨⟨y, fun a => hb ?_⟩, rfl⟩
  rw [P.bLie_act, P.bLie_scale, EigenSplit.mem_eigenSub.1 hy a, RingHom.comp_apply, algebraMap_smul]
end GlobalTheory.DetInv.PadicInclusionHoms
