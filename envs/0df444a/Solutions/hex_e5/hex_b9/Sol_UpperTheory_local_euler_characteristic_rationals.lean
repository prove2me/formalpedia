-- Prove2me | solution 1 for UpperTheory.local_euler_characteristic_rationals
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:57:09.155847+00:00
-- url     : https://prove2.me/submissions/77d5c405-56d1-4645-bc53-a5b91899d3f3

import Definitions.hex_8e.hex_af.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_IsHostFrame
import Definitions.hex_c6.hex_58.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNormalised_a407f4592f87c8cd
import Definitions.hex_53.hex_8d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_LocalEulerCharacteristicRationals
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_fe.hex_52.Thm_P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
import Theorems.hex_e0.hex_15.Thm_P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
import Theorems.hex_9e.hex_bb.Thm_P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
attribute [local simp] P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
attribute [local simp] P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right


section
open Matrix IsLocalRing ReciprocityTheory.Gal UpperTheory.V.HV UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.UnitaryThreeInertia Module
private theorem ef_eq_one (v : Pl) : v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ = 1 := by
  classical
  haveI : Fintype ((v.asIdeal.under ℤ).primesOver (NumberField.RingOfIntegers ℚ)) := Fintype.ofFinite _
  have hsum := Ideal.sum_ramification_inertia_eq_finrank (v.asIdeal.under ℤ) (NumberField.RingOfIntegers ℚ)
  rw [NumberField.RingOfIntegers.rank, Module.finrank_self] at hsum
  have hmem : v.asIdeal ∈ (v.asIdeal.under ℤ).primesOver (NumberField.RingOfIntegers ℚ) :=
    ⟨inferInstance, ⟨rfl⟩⟩
  have hle := Finset.single_le_sum
    (f := fun q : (v.asIdeal.under ℤ).primesOver (NumberField.RingOfIntegers ℚ) =>
      q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ (⟨v.asIdeal, hmem⟩ : (v.asIdeal.under ℤ).primesOver _))
  have he := Ideal.ramificationIdx_pos v.asIdeal ℤ
  have hf := Ideal.inertiaDeg_pos v.asIdeal ℤ
  simp only at hle
  rw [hsum] at hle
  have := Nat.mul_pos he hf
  omega
end

set_option autoImplicit false
open Matrix IsLocalRing ReciprocityTheory.Gal UpperTheory.V.HV UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.UnitaryThreeInertia Module
namespace UpperTheory
theorem _root_.solution :
    LocalFiniteness → LocalEulerChar → ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] (l : ℕ) [Fact l.Prime] (k M : Type) [Field k] [Finite k] [CharP k l] [AddCommGroup M] [Module k M] [Finite M] [TopologicalSpace M] [DiscreteTopology M] (A : ValuationSubring Ω) (v : Pl) (ρ : Representation k (Dec (F := ℚ) A) M),
        Formalism.ConjugateSelfDual.IsPlaceOver A v → ContAction ρ →
        Module.Finite k (H1 ρ) ∧ Module.Finite k (H2 ρ) ∧
          (((l : ℕ) : NumberField.RingOfIntegers ℚ) ∈ v.asIdeal → finrank k (H1 ρ) = finrank k (H0 ρ) + finrank k (H2 ρ) + finrank k M) ∧
          (((l : ℕ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal → finrank k (H1 ρ) = finrank k (H0 ρ) + finrank k (H2 ρ)) := by
  intro hFin hEC Ω _ _ _ l _ k M _ _ _ _ _ _ _ _ A v ρ hv hc
  classical
  haveI : CharP k (l ^ 1) := by rw [pow_one]; infer_instance
  let φ : ZMod (l ^ 1) →+* k := ZMod.castHom (dvd_refl _) k
  letI : Module (ZMod (l ^ 1)) M := Module.compHom M φ
  haveI : LinearMap.CompatibleSMul M M (ZMod (l ^ 1)) k := ⟨fun f c x => f.map_smul (φ c) x⟩
  let ρ' : Representation (ZMod (l ^ 1)) (Dec (F := ℚ) A) M :=
    { toFun := fun g => (ρ g).restrictScalars (ZMod (l ^ 1))
      map_one' := by ext x; simp
      map_mul' := fun g h => by ext x; simp }
  have hc' : ContAction ρ' := hc
  have hF := hFin ℚ Ω l 1 M A ρ' v one_pos hv hc'
  have hE := hEC ℚ Ω l 1 M A ρ' v one_pos hv hc'
  have e1 : H1 ρ' ≃ H1 ρ := subquotEquiv _ _ _ _ (fun _ => Iff.rfl) (fun _ => Iff.rfl)
  have e2 : H2 ρ' ≃ H2 ρ := subquotEquiv _ _ _ _ (fun _ => Iff.rfl) (fun _ => Iff.rfl)
  have e0 : ↥(H0 ρ') ≃ ↥(H0 ρ) := Equiv.subtypeEquivRight (fun _ => Iff.rfl)
  haveI := hF.2.1
  haveI := hF.2.2.1
  haveI : Finite (H1 ρ) := Finite.of_equiv _ e1
  haveI : Finite (H2 ρ) := Finite.of_equiv _ e2
  haveI : Module.Finite k (H1 ρ) := Module.Finite.of_finite
  haveI : Module.Finite k (H2 ρ) := Module.Finite.of_finite
  haveI : Module.Finite k M := Module.Finite.of_finite
  haveI : Module.Finite k ↥(H0 ρ) := Module.Finite.of_finite
  have hq : 1 < Nat.card k := Finite.one_lt_card
  have inj := Nat.pow_right_injective (show 2 ≤ Nat.card k by omega)
  have c1 : Nat.card (H1 ρ') = Nat.card k ^ finrank k (H1 ρ) := by
    rw [Nat.card_congr e1]; exact Module.natCard_eq_pow_finrank
  have c2 : Nat.card (H2 ρ') = Nat.card k ^ finrank k (H2 ρ) := by
    rw [Nat.card_congr e2]; exact Module.natCard_eq_pow_finrank
  have c0 : Nat.card ↥(H0 ρ') = Nat.card k ^ finrank k ↥(H0 ρ) := by
    rw [Nat.card_congr e0]; exact Module.natCard_eq_pow_finrank
  have cM : Nat.card M = Nat.card k ^ finrank k M := Module.natCard_eq_pow_finrank
  have hd : locDeg v = 1 := ef_eq_one v
  refine ⟨inferInstance, inferInstance, fun hl => ?_, fun hl => ?_⟩
  · have h := hE.1 hl
    rw [c1, c0, c2, cM, hd, pow_one, ← pow_add, ← pow_add] at h
    exact inj h
  · have h := hE.2 hl
    rw [c1, c0, c2, ← pow_add] at h
    exact inj h
end UpperTheory
