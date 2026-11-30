-- Prove2me | solution 1 for UpperTheory.V.HV.orbSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:56:21.640306+00:00
-- url     : https://prove2.me/submissions/49a41d2c-6ab6-4359-9ba7-1a0e970c3935

import Definitions.hex_0c.hex_a7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_LayerLe
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Analysis.Complex.Polynomial.Basic
import Definitions.hex_79.hex_da.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_OrbSum
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_fe.hex_52.Thm_P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
import Theorems.hex_e0.hex_15.Thm_P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
import Theorems.hex_9e.hex_bb.Thm_P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b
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


section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.Top UpperTheory.V.HV
private theorem ker_eq_bot_of_orderOf {Q : Type} [CommGroup Q] [Finite Q] (χ : Q →* ℂˣ)
    (h : orderOf χ = Nat.card Q) : χ.ker = ⊥ := by
  have h1 : χ ^ χ.ker.index = 1 := by
    ext x
    have : x ^ χ.ker.index ∈ χ.ker := Subgroup.pow_index_mem _ _
    rw [MonoidHom.mem_ker, map_pow] at this
    simp [MonoidHom.pow_apply, this]
  have h2 : Nat.card Q ∣ χ.ker.index := h ▸ orderOf_dvd_of_pow_eq_one h1
  have h3 : χ.ker.index = Nat.card Q := Nat.dvd_antisymm (Subgroup.index_dvd_card _) h2
  have h4 := Subgroup.card_mul_index χ.ker
  rw [h3] at h4
  have h5 : Nat.card χ.ker = 1 := by
    have hp : 0 < Nat.card Q := Nat.card_pos
    exact Nat.eq_of_mul_eq_mul_right hp (by rw [h4, one_mul])
  exact Subgroup.card_eq_one.1 h5
open Classical in
private theorem totient_le_card_ker {Γ : Type} [CommGroup Γ] [Finite Γ] [Fintype (Γ →* ℂˣ)] (H : Subgroup Γ)
    (hH : IsCyclic (Γ ⧸ H)) :
    Nat.totient H.index ≤ (Finset.univ.filter fun χ : Γ →* ℂˣ => χ.ker = H).card := by
  haveI : NeZero (Monoid.exponent (Γ ⧸ H)) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  obtain ⟨e⟩ := CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity (Γ ⧸ H) ℂ
  haveI : Finite ((Γ ⧸ H) →* ℂˣ) := Finite.of_equiv _ e.symm.toEquiv
  letI : Fintype ((Γ ⧸ H) →* ℂˣ) := Fintype.ofFinite _
  haveI : IsCyclic ((Γ ⧸ H) →* ℂˣ) := isCyclic_of_surjective e.symm e.symm.surjective
  have hc : Fintype.card ((Γ ⧸ H) →* ℂˣ) = H.index := by
    rw [← Nat.card_eq_fintype_card, Nat.card_congr e.toEquiv]; rfl
  rw [← IsCyclic.card_orderOf_eq_totient (α := (Γ ⧸ H) →* ℂˣ) (d := H.index) (hc ▸ dvd_rfl)]
  refine Finset.card_le_card_of_injOn (fun χ => χ.comp (QuotientGroup.mk' H)) ?_ ?_
  · intro χ hχ
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hχ ⊢
    have := ker_eq_bot_of_orderOf χ hχ
    rw [← MonoidHom.comap_ker, this, MonoidHom.comap_bot, QuotientGroup.ker_mk']
  · intro a _ b _ hab
    exact QuotientGroup.monoidHom_ext _ hab
end

set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.Top UpperTheory.V.HV
namespace UpperTheory.V.HV
theorem _root_.solution :
    ∀ (Γ : Type) [CommGroup Γ] [Finite Γ] (T : Finset (Subgroup Γ)), (∀ H ∈ T, IsCyclic (Γ ⧸ H)) → ∑ H ∈ T, Nat.totient H.index ≤ Nat.card Γ := by
  intro Γ _ _ T hT
  classical
  haveI : NeZero (Monoid.exponent Γ) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  obtain ⟨e⟩ := CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity Γ ℂ
  haveI : Finite (Γ →* ℂˣ) := Finite.of_equiv _ e.symm.toEquiv
  letI : Fintype (Γ →* ℂˣ) := Fintype.ofFinite _
  calc ∑ H ∈ T, Nat.totient H.index
      ≤ ∑ H ∈ T, (Finset.univ.filter fun χ : Γ →* ℂˣ => χ.ker = H).card :=
        Finset.sum_le_sum fun H hH => by convert totient_le_card_ker H (hT H hH)
    _ = (Finset.univ.filter fun χ : Γ →* ℂˣ => χ.ker ∈ T).card :=
        Finset.sum_card_fiberwise_eq_card_filter _ _ _
    _ ≤ Fintype.card (Γ →* ℂˣ) := Finset.card_le_univ _
    _ = Nat.card Γ := by rw [← Nat.card_eq_fintype_card, Nat.card_congr e.toEquiv]
end UpperTheory.V.HV
