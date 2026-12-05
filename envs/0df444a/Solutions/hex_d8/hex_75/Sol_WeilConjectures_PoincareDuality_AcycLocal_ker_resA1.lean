-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.AcycLocal.ker_resA1
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T09:21:32.32018+00:00
-- url     : https://prove2.me/submissions/cde4fb7f-af2b-4c68-a605-2781686d40db

import Mathlib
import Definitions.hex_95.hex_a6.Def_WeilConjectures_PoincareDuality_AcycLocalA1

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.AcycLocal.ker_resA1`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false

open Polynomial IsLocalRing
open scoped TensorProduct

namespace WeilConjectures.PoincareDuality.AcycLocal

section Residue

variable {A : Type} [CommRing A] [IsLocalRing A] (P : Ideal A[X]) [hPm : P.IsMaximal]
  (hP : P.comap C = maximalIdeal A)

end Residue

section A1

variable {A : Type} [CommRing A] [IsLocalRing A] [IsSepClosed (ResidueField A)]
  (P : Ideal A[X]) [hPm : P.IsMaximal] (hP : P.comap C = maximalIdeal A)

variable (g : A[X])
  (hgm : letI := kxAlg P hP; g.map (residue A) = minpoly (ResidueField A) (xbar P))

include hgm in

lemma P_eq : P = (maximalIdeal A).map C ⊔ Ideal.span {g} := by
  letI := kxAlg P hP
  haveI := kx_finite P hP
  refine le_antisymm (fun p hp ↦ ?_) (sup_le ?_ ?_)
  · have h0 : aeval (xbar P) (p.map (residue A)) = 0 := by
      have := (Ideal.Quotient.eq_zero_iff_mem.mpr hp)
      rwa [mk_eq_eval₂ P hP] at this
    obtain ⟨q, hq⟩ := minpoly.dvd (ResidueField A) (xbar P) h0
    obtain ⟨q', rfl⟩ := Polynomial.map_surjective (residue A) Ideal.Quotient.mk_surjective q
    have hk : p - g * q' ∈ RingHom.ker (mapRingHom (residue A)) := by
      simp only [RingHom.mem_ker, map_sub, map_mul, coe_mapRingHom]
      rw [hq, hgm, sub_self]
    rw [Polynomial.ker_mapRingHom, IsLocalRing.ker_residue] at hk
    have e : p = (p - g * q') + g * q' := by ring
    rw [e]
    exact Ideal.add_mem _ (Ideal.mem_sup_left hk)
      (Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)))
  · rw [Ideal.map_le_iff_le_comap]; exact maximalIdeal_le_comap P hP
  · rw [Ideal.span_le, Set.singleton_subset_iff]; exact g_mem P hP g hgm

lemma resA1_mk (p : A[X]) : resA1 P hP g hgm (AdjoinRoot.mk g p) = Ideal.Quotient.mk P p := by
  rw [resA1, AdjoinRoot.lift_mk]
  have h : (eval₂RingHom (algebraMap A (Kx P)) (xbar P)) = (Ideal.Quotient.mk P) := by
    refine Polynomial.ringHom_ext (fun c ↦ ?_) ?_ <;> simp [xbar]; rfl
  exact RingHom.congr_fun h p

/-- Kernel of the residue map of A[X]/(g) -/
theorem _root_.solution : RingHom.ker (resA1 P hP g hgm) = (maximalIdeal A).map (algebraMap A (A1 g)) := by
  refine le_antisymm (fun z hz ↦ ?_) ?_
  · obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective z
    rw [RingHom.mem_ker, resA1_mk, Ideal.Quotient.eq_zero_iff_mem,
      P_eq P hP g hgm] at hz
    have hmap : ((maximalIdeal A).map C ⊔ Ideal.span {g}).map (AdjoinRoot.mk g) ≤
        (maximalIdeal A).map (algebraMap A (A1 g)) := by
      rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton, AdjoinRoot.mk_self,
        Ideal.span_singleton_eq_bot.mpr rfl, sup_bot_eq, Ideal.map_map]
      rfl
    exact hmap (Ideal.mem_map_of_mem _ hz)
  · rw [Ideal.map_le_iff_le_comap]
    intro c hc
    rw [Ideal.mem_comap, RingHom.mem_ker]
    change resA1 P hP g hgm (AdjoinRoot.mk g (C c)) = 0
    rw [resA1_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact maximalIdeal_le_comap P hP hc

end A1

end WeilConjectures.PoincareDuality.AcycLocal
end

end
