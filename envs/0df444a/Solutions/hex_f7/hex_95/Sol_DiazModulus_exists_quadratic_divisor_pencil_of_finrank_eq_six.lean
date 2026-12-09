-- Prove2me | solution 1 for DiazModulus.exists_quadratic_divisor_pencil_of_finrank_eq_six
-- status  : ACCEPTED   (prove)
-- author  : @carlok
-- created : 2026-12-09T13:30:15.658363+00:00
-- url     : https://prove2.me/submissions/ca9c3610-8e4a-4ab3-8e4a-718d41619c0a

import Mathlib
import Theorems.hex_53.hex_f0.Thm_DiazModulus_exists_subalgebra_codim_sub_two_of_isotropic_finrank_sq_eq_succ
import Theorems.hex_ec.hex_8e.Thm_DiazModulus_codim_one_subalgebra_adjoinRoot_eq_scalars_sup_conductor
import Theorems.hex_b0.hex_cb.Thm_DiazModulus_mul_eq_zero_of_isotropic_eigenvector_of_mul_mem
import Theorems.hex_5e.hex_04.Thm_DiazModulus_exists_pencil_member_finrank_ker_ge
import Theorems.hex_a8.hex_71.Thm_DiazModulus_finrank_adjoinRoot_eq_natDegree

open Polynomial

namespace DiazModulus

/-- `π₀` of degree 2 and a nonzero `g` of degree ≤ 1 are linearly independent. -/
theorem exists_quadratic_divisor_pencil_of_finrank_eq_six_aux_linIndep {k : Type*} [Field k] (π₀ : k[X]) (hπ : π₀.natDegree = 2)
    (u v : k) (huv : ¬ (u = 0 ∧ v = 0)) :
    LinearIndependent k ![π₀, C u + C v * X] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have hlc : π₀.coeff 2 ≠ 0 := by
    have hne : π₀ ≠ 0 := by rintro rfl; simp at hπ
    have := leadingCoeff_ne_zero.2 hne
    rwa [leadingCoeff, hπ] at this
  have c0 := congrArg (fun p => Polynomial.coeff p 0) hst
  have c1 := congrArg (fun p => Polynomial.coeff p 1) hst
  have c2 := congrArg (fun p => Polynomial.coeff p 2) hst
  simp [coeff_X, coeff_C] at c0 c1 c2
  have hs : s = 0 := by
    rcases c2 with h | h
    · exact h
    · exact absurd h hlc
  subst hs
  simp at c0 c1
  refine ⟨rfl, ?_⟩
  by_contra ht
  apply huv
  exact ⟨c0.resolve_left ht, c1.resolve_left ht⟩

/-- Step 7 (algebra): for `dim A = 6`, `dim S = 3`, `dim S² = 4`, `S³ ≠ S²`, there are `π₀ ∣ w` of
degree 2 and `g ∈ P₂ ∖ kπ₀` with `dim {ζ : π₀ζ ∈ S, gζ ∈ S} ≥ 2`. -/
theorem exists_quadratic_divisor_pencil_of_finrank_eq_six {k : Type*} [Field k] [IsAlgClosed k] (w : k[X]) (hw : w.natDegree = 6)
    (ψ₀ : AdjoinRoot w →ₗ[k] k) (hψ₀ : ∀ x : AdjoinRoot w, (∀ y, ψ₀ (x * y) = 0) → x = 0)
    (S : Submodule k (AdjoinRoot w)) (h1 : (1 : AdjoinRoot w) ∈ S) (hψS : ∀ s ∈ S * S, ψ₀ s = 0)
    (hS : Module.finrank k S = 3) (h2 : Module.finrank k ↥(S * S) = 4) (h3 : S * S * S ≠ S * S) :
    ∃ π₀ g : k[X], π₀ ∣ w ∧ π₀.natDegree = 2 ∧ g.natDegree ≤ 2 ∧ LinearIndependent k ![π₀, g] ∧
      2 ≤ Module.finrank k ↥(S.comap (LinearMap.mulLeft k (AdjoinRoot.mk w π₀)) ⊓ S.comap (LinearMap.mulLeft k (AdjoinRoot.mk w g))) := by
  classical
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw
  have hA : Module.finrank k (AdjoinRoot w) = 6 := by rw [finrank_adjoinRoot_eq_natDegree w hw0, hw]
  haveI : FiniteDimensional k (AdjoinRoot w) := Module.finite_of_finrank_pos (by omega)
  obtain ⟨B, hSB, hAB, I, hIS, hI, hIB⟩ :=
    exists_subalgebra_codim_sub_two_of_isotropic_finrank_sq_eq_succ (A := AdjoinRoot w) 3 ψ₀ hψ₀ S h1 hψS (by rw [hA]) hS h2 h3
  have hAB' : Module.finrank k (AdjoinRoot w) = Module.finrank k B + 1 := by simpa using hAB
  obtain ⟨π₀, hπw, hπdeg, hBmem⟩ := codim_one_subalgebra_adjoinRoot_eq_scalars_sup_conductor w hw0 B hAB'
  set p := AdjoinRoot.mk w π₀ with hp
  -- the generator ι of I
  have hI1 : Module.finrank k I = 1 := by omega
  obtain ⟨ιI, hιne, hιspan⟩ := finrank_eq_one_iff'.1 hI1
  set ι : AdjoinRoot w := ιI.1 with hιdef
  have hιne' : ι ≠ 0 := fun h => hιne (Subtype.ext h)
  have hιS : ι ∈ S := hIS ιI.2
  have hιp : p * ι = 0 := by
    rw [mul_comm]
    refine mul_eq_zero_of_isotropic_eigenvector_of_mul_mem ψ₀ hψ₀ B ι p ?_ ?_ ?_
    · apply hψS
      simpa using Submodule.mul_mem_mul hιS h1
    · intro y hy
      obtain ⟨c, hc⟩ := hιspan ⟨ι * y, hIB ι ιI.2 y hy⟩
      exact ⟨c, by simpa using (congrArg Subtype.val hc).symm⟩
    · intro y
      exact (hBmem _).2 ⟨0, y, by simp⟩
  set f : AdjoinRoot w →ₗ[k] AdjoinRoot w := LinearMap.mulLeft k p with hf
  set R := LinearMap.range f with hR
  have hRmem : ∀ x, x ∈ R ↔ ∃ y, p * y = x := fun x => by simp [hR, hf]
  -- 1 ∉ pA
  have h1R : (1 : AdjoinRoot w) ∉ R := by
    intro h
    obtain ⟨y, hy⟩ := (hRmem 1).1 h
    have htop : ∀ x : AdjoinRoot w, x ∈ B := fun x =>
      (hBmem x).2 ⟨0, y * x, by rw [map_zero, zero_add, ← mul_assoc, hy, one_mul]⟩
    have hBt : B = ⊤ := eq_top_iff.2 fun x _ => htop x
    rw [hBt] at hAB'
    rw [← Subalgebra.finrank_toSubmodule, Algebra.top_toSubmodule, finrank_top] at hAB'; omega
  haveI : Nontrivial (AdjoinRoot w) := Module.nontrivial_of_finrank_pos (R := k) (by omega)
  have hsplit : ∀ M : Submodule k (AdjoinRoot w), (1 : AdjoinRoot w) ∈ M → (∀ x ∈ M, x ∈ B) →
      Module.finrank k M = Module.finrank k ↥(M ⊓ R) + 1 := by
    intro M hM1 hMB
    have hsup : (M ⊓ R) ⊔ k ∙ (1 : AdjoinRoot w) = M := by
      apply le_antisymm
      · exact sup_le inf_le_left ((Submodule.span_singleton_le_iff_mem _ _).2 hM1)
      · intro x hx
        obtain ⟨c, y, hxy⟩ := (hBmem x).1 (hMB x hx)
        have hpy : p * y ∈ M := by
          have : p * y = x - c • (1 : AdjoinRoot w) := by
            rw [hxy, Algebra.algebraMap_eq_smul_one]; ring
          rw [this]; exact M.sub_mem hx (M.smul_mem c hM1)
        have : x = p * y + c • (1 : AdjoinRoot w) := by
          rw [hxy, Algebra.algebraMap_eq_smul_one]; ring
        rw [this]
        exact Submodule.add_mem_sup ⟨hpy, (hRmem _).2 ⟨y, rfl⟩⟩
          (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _))
    have hinf : (M ⊓ R) ⊓ k ∙ (1 : AdjoinRoot w) = ⊥ := by
      rw [eq_bot_iff]
      rintro z ⟨⟨_, hzR⟩, hz1⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz1
      by_cases hc : c = 0
      · simp [hc]
      · exfalso; apply h1R
        have := R.smul_mem c⁻¹ hzR
        rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
    have h := Submodule.finrank_sup_add_finrank_inf_eq (M ⊓ R) (k ∙ (1 : AdjoinRoot w))
    rw [hsup, hinf, finrank_bot, finrank_span_singleton one_ne_zero] at h
    omega
  have hSR : Module.finrank k ↥(S ⊓ R) = 2 := by
    have := hsplit S h1 (fun x hx => hSB hx); omega
  have hBR : Module.finrank k R = 4 := by
    have := hsplit (Subalgebra.toSubmodule B) B.one_mem (fun x hx => hx)
    have hle : R ≤ Subalgebra.toSubmodule B := by
      intro x hx
      obtain ⟨y, rfl⟩ := (hRmem x).1 hx
      exact (hBmem _).2 ⟨0, y, by simp⟩
    rw [inf_eq_right.2 hle] at this
    have hB5 : Module.finrank k (Subalgebra.toSubmodule B) = 5 := by
      rw [Subalgebra.finrank_toSubmodule]; omega
    omega
  have hAnn : Module.finrank k (LinearMap.ker f) = 2 := by
    have := LinearMap.finrank_range_add_finrank_ker f
    rw [← hR] at this
    omega
  -- Σ, Σ₀, Q₀ and the pencil
  set Sig := S.comap f with hSig
  set V₀ := LinearMap.ker (f.domRestrict Sig) with hV₀
  have hV₀mem : ∀ z : Sig, z ∈ V₀ ↔ p * z.1 = 0 := fun z => by
    simp [hV₀, hf, LinearMap.mem_ker, Subtype.ext_iff]
  have hV : Module.finrank k Sig = Module.finrank k V₀ + 2 := by
    have h := LinearMap.finrank_range_add_finrank_ker (f.domRestrict Sig)
    have hr : LinearMap.range (f.domRestrict Sig) = S ⊓ R := by
      rw [LinearMap.range_domRestrict, hSig, Submodule.map_comap_eq, hR, inf_comm]
    rw [hr, hSR, ← hV₀] at h
    omega
  set W₀ := (LinearMap.ker f).map S.mkQ with hW₀
  have hW₀le : Module.finrank k W₀ ≤ 1 := by
    have h := LinearMap.finrank_range_add_finrank_ker (S.mkQ.domRestrict (LinearMap.ker f))
    rw [LinearMap.range_domRestrict, hAnn] at h
    have hιker : ι ∈ LinearMap.ker f := by simpa [hf, LinearMap.mem_ker] using hιp
    have hpos : 0 < Module.finrank k (LinearMap.ker (S.mkQ.domRestrict (LinearMap.ker f))) := by
      refine Nat.pos_of_ne_zero fun h0 => ?_
      rw [Submodule.finrank_eq_zero] at h0
      have hm : (⟨ι, hιker⟩ : LinearMap.ker f) ∈
          LinearMap.ker (S.mkQ.domRestrict (LinearMap.ker f)) := by
        rw [LinearMap.mem_ker, LinearMap.domRestrict_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
        exact hιS
      rw [h0, Submodule.mem_bot] at hm
      exact hιne' (congrArg Subtype.val hm)
    rw [← hW₀] at h
    omega
  have hWd : W₀ = ⊥ ∨ Module.finrank k (AdjoinRoot w ⧸ S) ≤ Module.finrank k W₀ + 2 := by
    by_cases h0 : W₀ = ⊥
    · exact Or.inl h0
    · right
      have hq := Submodule.finrank_quotient_add_finrank S
      have : 0 < Module.finrank k W₀ :=
        Nat.pos_of_ne_zero fun h => h0 (Submodule.finrank_eq_zero.1 h)
      omega
  let φ₁ : Sig →ₗ[k] AdjoinRoot w ⧸ S := S.mkQ ∘ₗ Sig.subtype
  let φ₂ : Sig →ₗ[k] AdjoinRoot w ⧸ S :=
    S.mkQ ∘ₗ LinearMap.mulLeft k (AdjoinRoot.root w) ∘ₗ Sig.subtype
  have hφ₁ : ∀ z ∈ V₀, φ₁ z ∈ W₀ := by
    intro z hz
    refine ⟨z.1, ?_, rfl⟩
    simpa [hf, LinearMap.mem_ker] using (hV₀mem z).1 hz
  have hφ₂ : ∀ z ∈ V₀, φ₂ z ∈ W₀ := by
    intro z hz
    refine ⟨AdjoinRoot.root w * z.1, ?_, rfl⟩
    have := (hV₀mem z).1 hz
    rw [SetLike.mem_coe, LinearMap.mem_ker, hf, LinearMap.mulLeft_apply, mul_left_comm, this,
      mul_zero]
  have hV₀2 : 2 ≤ Module.finrank k V₀ := by
    rw [← hAnn]
    let e : LinearMap.ker f →ₗ[k] V₀ :=
      { toFun := fun x => ⟨⟨x.1, by
            show f x.1 ∈ S
            rw [LinearMap.mem_ker.1 x.2]; exact S.zero_mem⟩, by
          rw [hV₀mem]; exact LinearMap.mem_ker.1 x.2⟩
        map_add' := fun a b => rfl
        map_smul' := fun a b => rfl }
    apply LinearMap.finrank_le_finrank_of_injective (f := e)
    intro a b hab
    have : (e a).1.1 = (e b).1.1 := by rw [hab]
    exact Subtype.ext this
  obtain ⟨u, v, huv, hker⟩ :=
    exists_pencil_member_finrank_ker_ge V₀ W₀ φ₁ φ₂ hV hW₀le hWd hφ₁ hφ₂
  refine ⟨π₀, C u + C v * X, hπw, hπdeg, ?_, exists_quadratic_divisor_pencil_of_finrank_eq_six_aux_linIndep π₀ hπdeg u v huv, ?_⟩
  · rw [add_comm]; exact natDegree_linear_le.trans (by norm_num)
  · have hg : ∀ z : AdjoinRoot w, AdjoinRoot.mk w (C u + C v * X) * z =
        u • z + v • (AdjoinRoot.root w * z) := by
      intro z
      simp [map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_X, Algebra.smul_def]
      ring
    refine le_trans (hV₀2.trans hker) ?_
    let h : LinearMap.ker (u • φ₁ + v • φ₂) →ₗ[k]
        ↥(S.comap (LinearMap.mulLeft k (AdjoinRoot.mk w π₀)) ⊓
          S.comap (LinearMap.mulLeft k (AdjoinRoot.mk w (C u + C v * X)))) :=
      { toFun := fun z => ⟨z.1.1, by
          refine ⟨z.1.2, ?_⟩
          have hz := z.2
          simp only [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.smul_apply, φ₁, φ₂,
            LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.subtype_apply,
            LinearMap.mulLeft_apply, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add,
            Submodule.Quotient.mk_eq_zero] at hz
          show AdjoinRoot.mk w (C u + C v * X) * z.1.1 ∈ S
          rw [hg]; exact hz⟩
        map_add' := fun a b => rfl
        map_smul' := fun a b => rfl }
    apply LinearMap.finrank_le_finrank_of_injective (f := h)
    intro a b hab
    have : (h a).1 = (h b).1 := congrArg Subtype.val hab
    exact Subtype.ext (Subtype.ext this)

end DiazModulus

open Polynomial in
open DiazModulus in
theorem solution {k : Type*} [Field k] [IsAlgClosed k] (w : k[X]) (hw : w.natDegree = 6)
    (ψ₀ : AdjoinRoot w →ₗ[k] k) (hψ₀ : ∀ x : AdjoinRoot w, (∀ y, ψ₀ (x * y) = 0) → x = 0)
    (S : Submodule k (AdjoinRoot w)) (h1 : (1 : AdjoinRoot w) ∈ S) (hψS : ∀ s ∈ S * S, ψ₀ s = 0)
    (hS : Module.finrank k S = 3) (h2 : Module.finrank k ↥(S * S) = 4) (h3 : S * S * S ≠ S * S) :
    ∃ π₀ g : k[X], π₀ ∣ w ∧ π₀.natDegree = 2 ∧ g.natDegree ≤ 2 ∧ LinearIndependent k ![π₀, g] ∧
      2 ≤ Module.finrank k ↥(S.comap (LinearMap.mulLeft k (AdjoinRoot.mk w π₀)) ⊓ S.comap (LinearMap.mulLeft k (AdjoinRoot.mk w g))) :=
  DiazModulus.exists_quadratic_divisor_pencil_of_finrank_eq_six w hw ψ₀ hψ₀ S h1 hψS hS h2 h3
