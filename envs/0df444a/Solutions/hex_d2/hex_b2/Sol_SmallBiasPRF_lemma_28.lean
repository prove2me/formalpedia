-- Prove2me | solution 1 for SmallBiasPRF.lemma_28
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:38:05.992693+00:00
-- url     : https://prove2.me/submissions/4d579097-56c0-4646-ae69-9ad008e03c9a
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_56.hex_21.Def_SmallBiasPRF_HasMinRelDist
import Definitions.hex_2e.hex_71.Def_SmallBiasPRF_statePoly
import Theorems.hex_dd.hex_15.Thm_SmallBiasPRF_lemma_25

set_option autoImplicit false

open SmallBiasPRF in
theorem solution (n m₁ : ℕ) [NeZero n] [NeZero m₁]
    (H : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m₁ → ZMod 2)) (hH : HasMinRelDist H (7 / 16))
    (B : Finset (Fin n → ZMod 2)) (hB : B.Nonempty)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Module.Basis ι (ZMod 2) (Module.Dual (ZMod 2) (VB B)))
    {K : Type*} [Field K] [CharP K 2] (ω : K) (hω : ω ^ 2 + ω + 1 = 0)
    (S : (Fin n → ZMod 2) → ZMod 3) (hgap : 1 ≤ gap X ω S) :
    16 * {x : Fin m₁ | codeFunctional H B x ∈ Nspace X ω S}.ncard ≤ 9 * m₁ ∧
      7 * m₁ ≤ 16 * {x : Fin m₁ | codeFunctional H B x ∉ Nspace X ω S}.ncard := by
  classical
  have h25 := (lemma_25 n B hB X ω hω S hgap).1
  have h1 := Submodule.finrank_quotient_add_finrank (Nspace X ω S)
  have h2 := Subspace.finrank_add_finrank_dualCoannihilator_eq (Nspace X ω S)
  have h3 : Module.finrank (ZMod 2) (Module.Dual (ZMod 2) (VB B)) =
      Module.finrank (ZMod 2) (VB B) := Subspace.dual_finrank_eq
  have hpos : 0 < Module.finrank (ZMod 2) (Nspace X ω S).dualCoannihilator := by omega
  obtain ⟨v, hv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
  have hvmem := (Submodule.mem_dualCoannihilator v.1).mp v.2
  have hu : ((v.1 : VB B) : Fin n → ZMod 2) ≠ 0 := by
    intro h
    apply hv
    apply Subtype.ext
    apply Subtype.ext
    exact h
  have hw := hH _ hu
  have hw' : 7 * m₁ ≤ 16 * hammingNorm (H ((v.1 : VB B) : Fin n → ZMod 2)) := by
    have : (7 : ℝ) * (m₁ : ℝ) ≤ 16 * (hammingNorm (H ((v.1 : VB B) : Fin n → ZMod 2)) : ℝ) := by
      linarith
    exact_mod_cast this
  -- coordinates in `N` vanish on the codeword of `v`
  have hsub : {x : Fin m₁ | codeFunctional H B x ∈ Nspace X ω S} ⊆
      ((Finset.univ.filter fun x : Fin m₁ => ¬ H ((v.1 : VB B) : Fin n → ZMod 2) x ≠ 0 :
        Finset (Fin m₁)) : Set (Fin m₁)) := by
    intro x hx
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, not_not.mpr ?_⟩
    exact hvmem _ hx
  have hle := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at hle
  have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m₁)))
    (fun x : Fin m₁ => H ((v.1 : VB B) : Fin n → ZMod 2) x ≠ 0)
  rw [Finset.card_univ, Fintype.card_fin] at hsplit
  have hham : hammingNorm (H ((v.1 : VB B) : Fin n → ZMod 2)) =
      (Finset.univ.filter fun x : Fin m₁ => H ((v.1 : VB B) : Fin n → ZMod 2) x ≠ 0).card := rfl
  have hcompl := Set.ncard_add_ncard_compl {x : Fin m₁ | codeFunctional H B x ∈ Nspace X ω S}
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hcompl
  have hc : {x : Fin m₁ | codeFunctional H B x ∉ Nspace X ω S} =
      {x : Fin m₁ | codeFunctional H B x ∈ Nspace X ω S}ᶜ := rfl
  rw [hc]
  constructor <;> omega
