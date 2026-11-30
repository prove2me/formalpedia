-- Prove2me | solution 1 for UpperTheory.V.HV.gdFacts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:16:14.057831+00:00
-- url     : https://prove2.me/submissions/e643e9f4-221d-4a69-b159-7fab259c81c5

import Definitions.hex_0c.hex_a7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_LayerLe
import Definitions.hex_bd.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_PartOrd
import Definitions.hex_51.hex_f5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_CompAlg
import Definitions.hex_ce.hex_b9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_CompOrd
import Definitions.hex_aa.hex_b0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_OrbFacts
import Definitions.hex_95.hex_47.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_GdFacts
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_fe.hex_52.Thm_P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
import Theorems.hex_e0.hex_15.Thm_P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
import Theorems.hex_9e.hex_bb.Thm_P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
import Theorems.hex_25.hex_eb.Thm_UpperTheory_V_HV_compAlg
import Theorems.hex_dd.hex_1b.Thm_UpperTheory_V_HV_compOrd
import Theorems.hex_1d.hex_58.Thm_UpperTheory_V_HV_orbFacts
import Theorems.hex_11.hex_b7.Thm_UpperTheory_V_HV_partOrd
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
private theorem pow_eq_self_of_sq {M : Type} [Monoid M] {x : M} {n j : ℕ} (h2 : x ^ 2 = 1) (hn : x ^ n = 1)
    (hj : j.Coprime n) : x ^ j = x := by
  have h1 : orderOf x ∣ 2 := orderOf_dvd_of_pow_eq_one h2
  have h3 : orderOf x ∣ n := orderOf_dvd_of_pow_eq_one hn
  rcases (Nat.dvd_prime Nat.prime_two).1 h1 with h | h
  · rw [orderOf_eq_one_iff] at h
    simp [h]
  · have h2n : 2 ∣ n := h ▸ h3
    have hodd : ¬ 2 ∣ j := fun h2j =>
      absurd (Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left h2j hj) h2n) (by norm_num)
    obtain ⟨k, hk⟩ := Nat.odd_iff.mpr (Nat.two_dvd_ne_zero.mp hodd)
    rw [hk, pow_succ, pow_mul, h2, one_pow, one_mul]
end

set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.Top UpperTheory.V.HV
namespace UpperTheory.V.HV
theorem _root_.solution :
    ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] (K : Type) [Field K] [NumberField K] [Algebra K Ω] (l : ℕ) [Fact l.Prime] (e : ℕ) (O : Type) [CommRing O] [IsDomain O] (N : ℕ) [NeZero N]
      (ψ : DirichletCharacter O N), GD Ω K l e ψ → 5 ≤ l ∧ th0 l ψ = ψ ∧ kap l ψ = 1 ∧ chiP l ψ * comp l ψ = ψ ∧ comp l (chiP l ψ) = 1 ∧
        ¬ l ∣ orderOf (chiP l ψ) ∧ (comp l ψ ≠ 1 → l ∣ N ∧ (comp l ψ).conductor = l) ∧
        ∀ ψ' : DirichletCharacter O N, ψ'.toUnitHom.ker = ψ.toUnitHom.ker → GD Ω K l e ψ' ∧ comp l ψ' = comp l ψ := by
  intro Ω _ _ _ K _ _ _ l _ e O _ _ N _ ψ hG
  have hl : l.Prime := Fact.out
  have hpos : 0 < orderOf ψ := by
    rw [← (orbFacts O N ψ).1]
    exact Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  have hA := compAlg O N l hl
  have hcc : comp l (comp l ψ) = comp l ψ := (hA.2.2.2.2.2.1 ψ).1
  have hcd : ∀ χ : DirichletCharacter O N, orderOf (comp l χ) ∣ orderOf χ :=
    fun χ => (hA.2.2.2.2.2.1 χ).2.1
  have hP := (partOrd _ l hl ψ hpos).2.2.2.2.2.1 hG.ord
  have hth : th0 l ψ = ψ := hP.2
  have hkap : kap l ψ = 1 := hP.1
  have hchi : chiP l ψ = ψ * (comp l ψ)⁻¹ := by
    show th0 l ψ * (comp l (th0 l ψ))⁻¹ = _
    rw [hth]
  have hcn : comp l ψ ^ orderOf ψ = 1 := orderOf_dvd_iff_pow_eq_one.mp (hcd ψ)
  have hcchi : comp l (chiP l ψ) = 1 := by
    rw [hchi, hA.2.1, hA.2.2.2.1, hcc, mul_inv_cancel]
  have hchid : orderOf (chiP l ψ) ∣ orderOf ψ := by
    rw [orderOf_dvd_iff_pow_eq_one, hchi, mul_pow, inv_pow, pow_orderOf_eq_one, hcn, inv_one, mul_one]
  refine ⟨?_, hth, hkap, ?_, hcchi, fun h => hG.ord (h.trans hchid), ?_, ?_⟩
  · by_contra h
    have h2 := hl.two_le
    have g := hG.gen
    have lo := hG.l_odd
    interval_cases l
    · exact lo rfl
    · exact g (dvd_mul_right 2 e)
    · norm_num at hl
  · rw [hchi, inv_mul_cancel_right]
  · intro hne
    refine ⟨?_, ?_⟩
    · by_contra hN
      exact hne ((hA.2.2.2.2.2.1 ψ).2.2.1 hN)
    · have hO := (compOrd O N (comp l ψ) l hl).2.2.2 2 1 Nat.prime_two (Ne.symm hG.l_odd)
        (by rw [pow_one]; exact hG.ine) (by rwa [hcc])
      rw [hcc] at hO
      exact hO.2
  · intro ψ' hker
    obtain ⟨j, hj, rfl⟩ := ((orbFacts O N ψ).2.2.1 ψ').1 hker
    have hcj : comp l (ψ ^ j) = comp l ψ := by
      rw [hA.2.2.2.2.1]
      exact pow_eq_self_of_sq hG.ine hcn hj
    refine ⟨?_, hcj⟩
    have hord : orderOf (ψ ^ j) = orderOf ψ := Nat.Coprime.orderOf_pow hj.symm
    have hP' : ¬ l ∣ orderOf (ψ ^ j) := by
      rw [hord]
      exact hG.ord
    have hth' : th0 l (ψ ^ j) = ψ ^ j :=
      ((partOrd _ l hl (ψ ^ j) (hord ▸ hpos)).2.2.2.2.2.1 hP').2
    have hchi' : chiP l (ψ ^ j) = chiP l ψ ^ j := by
      show th0 l (ψ ^ j) * (comp l (th0 l (ψ ^ j)))⁻¹ = _
      rw [hth', hcj, hchi, mul_pow, inv_pow, pow_eq_self_of_sq hG.ine hcn hj]
    have hkc : (MulChar.toUnitHom (chiP l (ψ ^ j))).ker = (MulChar.toUnitHom (chiP l ψ)).ker :=
      ((orbFacts O N (chiP l ψ)).2.2.1 _).2 ⟨j, Nat.Coprime.coprime_dvd_right hchid hj, hchi'⟩
    have hpow : ∀ (χ : DirichletCharacter O N) (k : ℕ), (χ ^ k) (-1) = χ (-1) ^ k := by
      intro χ k
      have h := MulChar.pow_apply_coe χ k (-1)
      rwa [Units.val_neg, Units.val_one] at h
    have h1 : (1 : DirichletCharacter O N) (-1) = 1 := by
      have h := MulChar.one_apply_coe (R' := O) (-1 : (ZMod N)ˣ)
      rwa [Units.val_neg, Units.val_one] at h
    have hpar : PsiEven e (ψ ^ j) := by
      show (ψ ^ j) (-1) = (-1) ^ e
      have hx2 : ψ (-1) ^ 2 = 1 := by rw [← map_pow, neg_one_sq, map_one]
      have hxn : ψ (-1) ^ orderOf ψ = 1 := by rw [← hpow, pow_orderOf_eq_one, h1]
      rw [hpow, pow_eq_self_of_sq hx2 hxn hj]
      exact hG.par
    have hk : (Chr.dirG ℚ Ω (chiP l (ψ ^ j))).ker = (Chr.dirG ℚ Ω (chiP l ψ)).ker := by
      unfold Chr.dirG
      rw [← MonoidHom.comap_ker, ← MonoidHom.comap_ker, hkc]
    exact
      { l_odd := hG.l_odd, e_pos := hG.e_pos, N_even := hG.N_even, ord := hP',
        ine := by rw [hcj]; exact hG.ine, par := hpar, quad := hG.quad, imag := hG.imag,
        l_cop := hG.l_cop, cop := hG.cop, eta := by rw [hk]; exact hG.eta, gen := hG.gen }
end UpperTheory.V.HV
