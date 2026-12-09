-- Prove2me | solution 1 for DiazModulus.codim_one_subalgebra_adjoinRoot_eq_scalars_sup_conductor
-- status  : ACCEPTED   (prove)
-- author  : @carlok
-- created : 2026-12-09T13:32:09.487727+00:00
-- url     : https://prove2.me/submissions/b134d8f9-2ff9-4621-a03a-68d591ea7762

import Mathlib
import Theorems.hex_a8.hex_71.Thm_DiazModulus_finrank_adjoinRoot_eq_natDegree
import Theorems.hex_37.hex_1b.Thm_DiazModulus_exists_algHom_of_mul_sub_smul_mem

open Polynomial

namespace DiazModulus

/-- `dim (π̄ A) = deg w − deg π` for `π ∣ w`. -/
theorem codim_one_subalgebra_adjoinRoot_eq_scalars_sup_conductor_aux_range {k : Type*} [Field k] (w π : k[X]) (hw : w ≠ 0)
    (hπ : π ∣ w) :
    Module.finrank k (LinearMap.range (LinearMap.mulLeft k (AdjoinRoot.mk w π))) + π.natDegree =
      w.natDegree := by
  obtain ⟨q, rfl⟩ := hπ
  have hπ0 : π ≠ 0 := left_ne_zero_of_mul hw
  have hq0 : q ≠ 0 := right_ne_zero_of_mul hw
  rw [natDegree_mul hπ0 hq0]
  let j : degreeLT k q.natDegree →ₗ[k] AdjoinRoot (π * q) :=
    (LinearMap.mulLeft k (AdjoinRoot.mk (π * q) π)).comp
      ((AdjoinRoot.mkₐ (π * q)).toLinearMap.comp (degreeLT k _).subtype)
  have hj : ∀ r, j r = AdjoinRoot.mk (π * q) (π * (r : k[X])) := by
    intro r; simp [j]
  have hjinj : Function.Injective j := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro r hr
    rw [hj, AdjoinRoot.mk_eq_zero] at hr
    have hqr : q ∣ (r : k[X]) := (mul_dvd_mul_iff_left hπ0).1 hr
    have hd := r.2
    rw [mem_degreeLT, ← degree_eq_natDegree hq0] at hd
    exact Subtype.ext (eq_zero_of_dvd_of_degree_lt hqr hd)
  have hrange : LinearMap.range j = LinearMap.range (LinearMap.mulLeft k (AdjoinRoot.mk (π * q) π)) := by
    apply le_antisymm
    · rintro _ ⟨r, rfl⟩
      exact ⟨_, rfl⟩
    · rintro _ ⟨y, rfl⟩
      obtain ⟨h, rfl⟩ := AdjoinRoot.mk_surjective y
      have hmem : h % q ∈ degreeLT k q.natDegree := by
        rw [mem_degreeLT, ← degree_eq_natDegree hq0]; exact degree_mod_lt h hq0
      refine ⟨⟨h % q, hmem⟩, ?_⟩
      rw [hj]
      simp only [LinearMap.mulLeft_apply, ← map_mul]
      rw [AdjoinRoot.mk_eq_mk]
      refine ⟨-(h / q), ?_⟩
      have := EuclideanDomain.mod_add_div h q
      linear_combination π * this
  rw [← hrange, LinearMap.finrank_range_of_inj hjinj]
  rw [(degreeLTEquiv k _).finrank_eq, Module.finrank_fin_fun]; omega

/-- Step 7: a subalgebra of codimension 1 in `k[X]/(w)` is `k ⊕ π₀A` with `π₀ ∣ w`,
`deg π₀ = 2` (`π₀A` is the conductor). -/
theorem codim_one_subalgebra_adjoinRoot_eq_scalars_sup_conductor {k : Type*} [Field k] (w : k[X]) (hw : w ≠ 0) (B : Subalgebra k (AdjoinRoot w))
    (hB : Module.finrank k (AdjoinRoot w) = Module.finrank k B + 1) :
    ∃ π₀ : k[X], π₀ ∣ w ∧ π₀.natDegree = 2 ∧ ∀ x : AdjoinRoot w, x ∈ B ↔
      ∃ (c : k) (y : AdjoinRoot w), x = algebraMap k (AdjoinRoot w) c + AdjoinRoot.mk w π₀ * y := by
  haveI : FiniteDimensional k (AdjoinRoot w) := (AdjoinRoot.powerBasis hw).finite
  have hA := finrank_adjoinRoot_eq_natDegree w hw
  set BB := Subalgebra.toSubmodule B
  have hBB : Module.finrank k BB = Module.finrank k B := rfl
  -- an element outside B
  obtain ⟨a, ha⟩ : ∃ a : AdjoinRoot w, a ∉ B := by
    by_contra h
    push_neg at h
    have : BB = ⊤ := eq_top_iff.2 (fun x _ => h x)
    have h2 : Module.finrank k BB = Module.finrank k (AdjoinRoot w) := by rw [this, finrank_top]
    omega
  have ha0 : a ≠ 0 := fun h => ha (h ▸ B.zero_mem)
  -- A = B + k a
  have hdec : ∀ y : AdjoinRoot w, ∃ b ∈ B, ∃ c : k, y = b + c • a := by
    have hinf : BB ⊓ (k ∙ a) = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      obtain ⟨hx1, hx2⟩ := Submodule.mem_inf.1 hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx2
      by_cases hc : c = 0
      · simp [hc]
      exfalso; apply ha
      have := BB.smul_mem c⁻¹ hx1
      rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq BB (k ∙ a)
    rw [hinf, finrank_bot, finrank_span_singleton ha0] at h1
    have htop : BB ⊔ (k ∙ a) = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
    intro y
    have hy : y ∈ BB ⊔ (k ∙ a) := htop ▸ Submodule.mem_top
    obtain ⟨b, hb, z, hz, rfl⟩ := Submodule.mem_sup.1 hy
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
    exact ⟨b, hb, c, rfl⟩
  -- the character
  obtain ⟨ε, hε⟩ := exists_algHom_of_mul_sub_smul_mem B a ha (fun x hx => by
    obtain ⟨b, hb, c, hbc⟩ := hdec (x * a)
    exact ⟨c, by rw [hbc, add_sub_cancel_right]; exact hb⟩)
  -- conductor membership
  have hcond : ∀ x : AdjoinRoot w, (∀ y, x * y ∈ B) ↔ ∃ z : B, ε z = 0 ∧ (z : AdjoinRoot w) = x := by
    intro x
    constructor
    · intro h
      have hxB : x ∈ B := by simpa using h 1
      refine ⟨⟨x, hxB⟩, ?_, rfl⟩
      have h1 := hε ⟨x, hxB⟩
      have h2 := h a
      have h3 : ε ⟨x, hxB⟩ • a ∈ B := by
        have := B.sub_mem h2 h1
        simpa using this
      by_contra hne
      apply ha
      have := B.smul_mem h3 (ε ⟨x, hxB⟩)⁻¹
      rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at this
    · rintro ⟨z, hz, rfl⟩ y
      obtain ⟨b, hb, c, rfl⟩ := hdec y
      have hza : (z : AdjoinRoot w) * a ∈ B := by
        have := hε z; rwa [hz, zero_smul, sub_zero] at this
      rw [mul_add, mul_smul_comm]
      exact B.add_mem (B.mul_mem z.2 hb) (B.smul_mem hza c)
  -- the conductor as an ideal of k[X]
  let Jp : Ideal k[X] :=
    { carrier := {h | ∀ y, AdjoinRoot.mk w h * y ∈ B}
      add_mem' := by
        intro h1 h2 hh1 hh2 y
        simp only [Set.mem_setOf_eq, map_add, add_mul] at *
        exact B.add_mem (hh1 y) (hh2 y)
      zero_mem' := by
        intro y; simp only [map_zero, zero_mul]; exact B.zero_mem
      smul_mem' := by
        intro c h hh y
        simp only [Set.mem_setOf_eq, smul_eq_mul, map_mul] at *
        rw [mul_comm (AdjoinRoot.mk w c), mul_assoc]
        exact hh _ }
  have hJp : ∀ h, h ∈ Jp ↔ ∀ y, AdjoinRoot.mk w h * y ∈ B := fun h => Iff.rfl
  set π₀ := Submodule.IsPrincipal.generator Jp
  have hgen : ∀ h, h ∈ Jp ↔ π₀ ∣ h := by
    intro h
    rw [← Submodule.IsPrincipal.span_singleton_generator Jp]
    exact Ideal.mem_span_singleton
  have hπw : π₀ ∣ w := (hgen w).1 (by
    rw [hJp]; intro y; rw [AdjoinRoot.mk_self, zero_mul]; exact B.zero_mem)
  have hπJ : ∀ y, AdjoinRoot.mk w π₀ * y ∈ B := (hJp π₀).1 ((hgen π₀).2 dvd_rfl)
  -- conductor = π̄₀ A
  have hcondπ : ∀ x : AdjoinRoot w, (∀ y, x * y ∈ B) ↔
      x ∈ LinearMap.range (LinearMap.mulLeft k (AdjoinRoot.mk w π₀)) := by
    intro x
    obtain ⟨h, rfl⟩ := AdjoinRoot.mk_surjective x
    constructor
    · intro hx
      obtain ⟨q, rfl⟩ := (hgen h).1 hx
      exact ⟨AdjoinRoot.mk w q, by simp⟩
    · rintro ⟨y, hy⟩ y'
      rw [← hy, LinearMap.mulLeft_apply, mul_assoc]; exact hπJ _
  -- dimensions
  let ε' : B →ₗ[k] k := ε.toLinearMap
  have hεsurj : Function.Surjective ε' := fun c => ⟨algebraMap k B c, by simp [ε']⟩
  have hrk := LinearMap.finrank_range_add_finrank_ker ε'
  rw [LinearMap.range_eq_top.2 hεsurj, finrank_top, Module.finrank_self] at hrk
  let jK : LinearMap.ker ε' →ₗ[k] AdjoinRoot w := B.val.toLinearMap.comp (LinearMap.ker ε').subtype
  have hjK : Function.Injective jK := by
    intro x y hxy
    exact Subtype.ext (Subtype.ext hxy)
  have hrangeK : LinearMap.range jK = LinearMap.range (LinearMap.mulLeft k (AdjoinRoot.mk w π₀)) := by
    ext x
    rw [← hcondπ, hcond]
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨z.1, z.2, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, hz⟩, rfl⟩
  have hdK := LinearMap.finrank_range_of_inj hjK
  rw [hrangeK] at hdK
  have hR := codim_one_subalgebra_adjoinRoot_eq_scalars_sup_conductor_aux_range w π₀ hw hπw
  have hdle : π₀.natDegree ≤ w.natDegree := natDegree_le_of_dvd hπw hw
  -- dim B ≥ 1
  have hB1 : 1 ≤ Module.finrank k B := by
    have hnt : Nontrivial (AdjoinRoot w) := Module.nontrivial_of_finrank_pos (R := k) (by omega)
    have : (1 : AdjoinRoot w) ∈ BB := B.one_mem
    have hsp : (k ∙ (1 : AdjoinRoot w)) ≤ BB := (Submodule.span_singleton_le_iff_mem _ _).2 this
    have := Submodule.finrank_mono hsp
    rw [finrank_span_singleton one_ne_zero] at this
    exact this
  refine ⟨π₀, hπw, by omega, fun x => ?_⟩
  constructor
  · intro hx
    refine ⟨ε ⟨x, hx⟩, ?_⟩
    have hmem : x - algebraMap k (AdjoinRoot w) (ε ⟨x, hx⟩) ∈
        LinearMap.range (LinearMap.mulLeft k (AdjoinRoot.mk w π₀)) := by
      rw [← hcondπ, hcond]
      refine ⟨⟨x, hx⟩ - algebraMap k B (ε ⟨x, hx⟩), by simp, by simp⟩
    obtain ⟨y, hy⟩ := hmem
    refine ⟨y, ?_⟩
    rw [LinearMap.mulLeft_apply] at hy
    rw [hy]; ring
  · rintro ⟨c, y, rfl⟩
    exact B.add_mem (B.algebraMap_mem c) (hπJ y)

end DiazModulus

open Polynomial in
open DiazModulus in
theorem solution {k : Type*} [Field k] (w : k[X]) (hw : w ≠ 0) (B : Subalgebra k (AdjoinRoot w))
    (hB : Module.finrank k (AdjoinRoot w) = Module.finrank k B + 1) :
    ∃ π₀ : k[X], π₀ ∣ w ∧ π₀.natDegree = 2 ∧ ∀ x : AdjoinRoot w, x ∈ B ↔
      ∃ (c : k) (y : AdjoinRoot w), x = algebraMap k (AdjoinRoot w) c + AdjoinRoot.mk w π₀ * y :=
  DiazModulus.codim_one_subalgebra_adjoinRoot_eq_scalars_sup_conductor w hw B hB
