-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.PS.gen_ex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:23:54.460575+00:00
-- url     : https://prove2.me/submissions/f9f3d6fe-73f2-4319-8530-0aba21e01391

import Definitions.hex_4c.hex_43.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IrreducibleParity_Fv
import Definitions.hex_ab.hex_99.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_LatCls
import Definitions.hex_d2.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IrreducibleParity_MemCOfInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace UpperTheory.V.Z.Sym.Loc.PS
open QuadraticAlgebra
variable {O : Type} [CommRing O] {K : Type} [Field K] [Algebra O K] {τ : K}
variable [IsDomain O] [IsDiscreteValuationRing O]
private theorem exists_norm_ne_zero_of_isLat {S : Set (Etau K τ)} (hτ : τ ^ 2 - 4 ≠ 0) (h2 : (2 : K) ≠ 0)
    (h : IsLat O τ S) : ∃ w ∈ S, QuadraticAlgebra.norm w ≠ 0 := by
  by_contra hc
  push_neg at hc
  obtain ⟨f, hf⟩ := h.fg
  have hB : ∀ w ∈ S, ∀ v ∈ S,
      2 * w.re * v.re + τ * (w.re * v.im + w.im * v.re) + 2 * w.im * v.im = 0 := by
    intro w hw v hv
    have hwv : w + v ∈ S := by
      rw [hf] at hw hv ⊢
      exact add_mem hw hv
    have e1 := hc w hw
    have e2 := hc v hv
    have e3 := hc _ hwv
    simp only [norm_def, re_add, im_add] at e1 e2 e3
    linear_combination e3 - e1 - e2
  have hall : ∀ x ∈ Submodule.span K S, ∀ v ∈ S,
      2 * x.re * v.re + τ * (x.re * v.im + x.im * v.re) + 2 * x.im * v.im = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact hB x hx
    | zero => intro v _; simp
    | add x y _ _ hx hy =>
      intro v hv
      simp only [re_add, im_add]
      linear_combination hx v hv + hy v hv
    | smul c x _ hx =>
      intro v hv
      simp only [re_smul, im_smul, smul_eq_mul]
      linear_combination c * hx v hv
  rw [h.span] at hall
  have key : ∀ w ∈ S, w = 0 := by
    intro w hw
    have e1 := hall 1 Submodule.mem_top w hw
    have e2 := hall ω Submodule.mem_top w hw
    simp only [re_one, im_one, omega_re, omega_im] at e1 e2
    have him : w.im = 0 := by
      have e : (τ ^ 2 - 4) * w.im = 0 := by linear_combination τ * e1 - 2 * e2
      exact (mul_eq_zero.1 e).resolve_left hτ
    have hre : w.re = 0 := by
      have e : 2 * w.re = 0 := by linear_combination e1 - τ * him
      exact (mul_eq_zero.1 e).resolve_left h2
    ext <;> simp [hre, him]
  have hbot : Submodule.span K S = ⊥ := by
    rw [Submodule.span_eq_bot]
    exact key
  rw [h.span] at hbot
  exact top_ne_bot hbot
private theorem isIntegral_of_norm_and_norm_add_one_integral {x : Etau K τ} (h1 : QuadraticAlgebra.norm x ∈ (algebraMap O K).range)
    (h2 : QuadraticAlgebra.norm (x + 1) ∈ (algebraMap O K).range) : IsIntegral O x := by
  obtain ⟨n, hn⟩ := h1
  obtain ⟨m, hm⟩ := h2
  refine ⟨Polynomial.X ^ 2 - Polynomial.C (m - n - 1) * Polynomial.X + Polynomial.C n, by monicity!, ?_⟩
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C,
    Polynomial.eval₂_X_pow, Polynomial.eval₂_X, Polynomial.eval₂_one, IsScalarTower.algebraMap_apply O K (Etau K τ), map_sub,
    map_one, hn, hm, algebraMap_norm_eq_mul_star, star_add, star_one]
  ring
private theorem exists_denominator_norm_span_finset [IsFractionRing O K] (f : Finset (Etau K τ)) :
    ∃ d : O, d ≠ 0 ∧ ∀ w ∈ Submodule.span O (f : Set (Etau K τ)),
      algebraMap O K d * QuadraticAlgebra.norm w ∈ (algebraMap O K).range := by
  classical
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors O)
    (insert τ (f.image (fun x : Etau K τ => x.re) ∪ f.image (fun x : Etau K τ => x.im)))
  refine ⟨(b : O) ^ 3, pow_ne_zero 3 (nonZeroDivisors.ne_zero b.2), ?_⟩
  have hint : ∀ w ∈ Submodule.span O (f : Set (Etau K τ)),
      IsLocalization.IsInteger O ((b : O) • w.re) ∧ IsLocalization.IsInteger O ((b : O) • w.im) := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      exact ⟨hb _ (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx))),
        hb _ (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)))⟩
    | zero => simp [IsLocalization.isInteger_zero]
    | add x y _ _ hx hy =>
      rw [re_add, im_add, smul_add, smul_add]
      exact ⟨IsLocalization.isInteger_add hx.1 hy.1, IsLocalization.isInteger_add hx.2 hy.2⟩
    | smul c x _ hx =>
      rw [re_smul, im_smul, smul_comm, smul_comm (b : O) c x.im]
      exact ⟨IsLocalization.isInteger_smul hx.1, IsLocalization.isInteger_smul hx.2⟩
  intro w hw
  obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := hint w hw
  obtain ⟨u, hu⟩ := hb τ (Finset.mem_insert_self _ _)
  refine ⟨(b : O) * p * p + u * p * q + (b : O) * q * q, ?_⟩
  simp only [map_add, map_mul, map_pow, hp, hq, hu, Algebra.smul_def, norm_def]
  ring
private theorem exists_norm_ne_zero_norm_div_integral_of_isLat {Δ : K} (L : IsLoc O Δ) (hτ : τ ^ 2 - 4 ≠ 0) {S : Set (Etau K τ)}
    (h : IsLat O τ S) : ∃ y ∈ S, QuadraticAlgebra.norm y ≠ 0 ∧
      ∀ w ∈ S, QuadraticAlgebra.norm w / QuadraticAlgebra.norm y ∈ (algebraMap O K).range := by
  haveI := L.frac
  have h2 : (2 : K) ≠ 0 := by
    have e := L.two.map (algebraMap O K)
    rw [map_ofNat] at e
    exact e.ne_zero
  obtain ⟨f, hf⟩ := h.fg
  obtain ⟨d, hd0, hd⟩ := exists_denominator_norm_span_finset (O := O) (τ := τ) f
  have hinj := IsFractionRing.injective O K
  have hdK : algebraMap O K d ≠ 0 := (map_ne_zero_iff _ hinj).2 hd0
  have hS : ∀ w ∈ S, w ∈ Submodule.span O (f : Set (Etau K τ)) := by
    intro w hw
    rw [hf] at hw
    exact hw
  obtain ⟨w0, hw0, hN0⟩ := exists_norm_ne_zero_of_isLat hτ h2 h
  have hTne : (IsDiscreteValuationRing.addVal O ''
      {a : O | a ≠ 0 ∧ ∃ w ∈ S, algebraMap O K a = algebraMap O K d * QuadraticAlgebra.norm w}).Nonempty := by
    obtain ⟨a, ha⟩ := hd w0 (hS w0 hw0)
    refine ⟨_, a, ⟨?_, w0, hw0, ha⟩, rfl⟩
    intro ha0
    rw [ha0, map_zero] at ha
    exact mul_ne_zero hdK hN0 ha.symm
  obtain ⟨_, ⟨a, ⟨ha0, y, hy, hay⟩, rfl⟩, hmin⟩ := WellFounded.has_min wellFounded_lt _ hTne
  have hNy : QuadraticAlgebra.norm y ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hay
    exact ha0 ((map_eq_zero_iff _ hinj).1 hay)
  refine ⟨y, hy, hNy, fun w hw => ?_⟩
  by_cases hNw : QuadraticAlgebra.norm w = 0
  · exact ⟨0, by rw [hNw, zero_div, map_zero]⟩
  obtain ⟨b, hb⟩ := hd w (hS w hw)
  have hb0 : b ≠ 0 := by
    intro hb0
    rw [hb0, map_zero] at hb
    exact mul_ne_zero hdK hNw hb.symm
  have hle : IsDiscreteValuationRing.addVal O a ≤ IsDiscreteValuationRing.addVal O b :=
    not_lt.1 (hmin _ ⟨b, ⟨hb0, w, hw, hb⟩, rfl⟩)
  obtain ⟨c, rfl⟩ := IsDiscreteValuationRing.addVal_le_iff_dvd.1 hle
  refine ⟨c, ?_⟩
  rw [map_mul] at hb
  rw [eq_div_iff hNy]
  apply mul_left_cancel₀ hdK
  linear_combination hb - (algebraMap O K c) * hay
end UpperTheory.V.Z.Sym.Loc.PS
end
end

set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Loc.PS
open QuadraticAlgebra
variable {O : Type} [CommRing O] {K : Type} [Field K] [Algebra O K] {τ : K}
variable [IsDomain O] [IsDiscreteValuationRing O]
namespace UpperTheory.V.Z.Sym.Loc.PS
theorem _root_.solution {Δ : K} (L : IsLoc O Δ) (hτ : τ ^ 2 - 4 ≠ 0) {S : Set (Etau K τ)} (h : IsLat O τ S) :
    ∃ y, Gen O τ S y := by
  obtain ⟨y, hy, hNy, hdiv⟩ := exists_norm_ne_zero_norm_div_integral_of_isLat L hτ h
  have hu : IsUnit y := isUnit_iff_norm_isUnit.2 (isUnit_iff_ne_zero.2 hNy)
  have hadd : ∀ w ∈ S, w + y ∈ S := by
    intro w hw
    obtain ⟨f, hf⟩ := h.fg
    rw [hf] at hw hy ⊢
    exact add_mem hw hy
  refine ⟨hu.unit, ⟨hy, fun w hw => ?_⟩⟩
  apply isIntegral_of_norm_and_norm_add_one_integral
  · rw [map_mul, map_units_inv, IsUnit.unit_spec, inv_mul_eq_div]
    exact hdiv w hw
  · have e : ((hu.unit⁻¹ : (Etau K τ)ˣ) : Etau K τ) * w + 1
        = ((hu.unit⁻¹ : (Etau K τ)ˣ) : Etau K τ) * (w + y) := by
      rw [mul_add, IsUnit.val_inv_mul]
    rw [e, map_mul, map_units_inv, IsUnit.unit_spec, inv_mul_eq_div]
    exact hdiv _ (hadd w hw)
end UpperTheory.V.Z.Sym.Loc.PS
