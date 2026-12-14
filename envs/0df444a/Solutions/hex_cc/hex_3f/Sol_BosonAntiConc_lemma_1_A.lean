-- Prove2me | solution 1 for BosonAntiConc.lemma_1_A
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T07:44:12.066519+00:00
-- url     : https://prove2.me/submissions/795de6be-841d-47e7-a1b3-7fd0b3fcedb9

import Mathlib
import Definitions.hex_4f.hex_b9.Def_BosonAntiConc_RepBasics

open BosonAntiConc

namespace P2M_cc3f70a8

/-- Composing the inverse of one equivariant equivalence out of `⊤` with another one gives an
equivariant equivalence between the targets. -/
lemma subEquiv_of_top {G : Type*} {W V : Type*}
    [AddCommGroup W] [Module ℂ W] [AddCommGroup V] [Module ℂ V]
    (ρ : G → Module.End ℂ W) (R : G → Module.End ℂ V)
    {A B : Submodule ℂ V}
    (e1 : (⊤ : Submodule ℂ W) ≃ₗ[ℂ] A) (he1 : IsEquivariantEquiv ρ R e1)
    (e2 : (⊤ : Submodule ℂ W) ≃ₗ[ℂ] B) (he2 : IsEquivariantEquiv ρ R e2) :
    SubEquivalent R R A B := by
  refine ⟨e1.symm.trans e2, ?_⟩
  intro g x y hxy
  have key : ((e1.symm y : (⊤ : Submodule ℂ W)) : W) =
      ρ g ((e1.symm x : (⊤ : Submodule ℂ W)) : W) := by
    have h1 := he1 g (e1.symm x) ⟨ρ g (e1.symm x), Submodule.mem_top⟩ rfl
    have h2 : e1 ⟨ρ g (e1.symm x), Submodule.mem_top⟩ = e1 (e1.symm y) := by
      apply Subtype.ext
      rw [h1, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, hxy]
    have h3 := e1.injective h2
    rw [← h3]
  simp only [LinearEquiv.trans_apply]
  exact he2 g _ _ key

section proj

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {ι : Type*} [DecidableEq ι]
  (Vr : ι → Submodule ℂ V) (hdec : DirectSum.IsInternal Vr)

/-- The projection onto the `j`-th summand of an internal direct sum decomposition. -/
noncomputable def proj (j : ι) : V →ₗ[ℂ] Vr j :=
  (DirectSum.component ℂ ι (fun i => Vr i) j) ∘ₗ
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap Vr) hdec).symm.toLinearMap

lemma proj_apply (j : ι) (v : V) :
    proj Vr hdec j v = (LinearEquiv.ofBijective (DirectSum.coeLinearMap Vr) hdec).symm v j := rfl

lemma proj_of_mem_same {j : ι} {x : V} (hx : x ∈ Vr j) : proj Vr hdec j x = ⟨x, hx⟩ := by
  rw [proj_apply]
  exact hdec.ofBijective_coeLinearMap_of_mem hx

lemma proj_of_mem_ne {i j : ι} (hij : i ≠ j) {x : V} (hx : x ∈ Vr i) : proj Vr hdec j x = 0 := by
  rw [proj_apply]
  exact hdec.ofBijective_coeLinearMap_of_mem_ne hij hx

lemma eq_of_proj {r : ι} {v : V} (h : ∀ j, j ≠ r → proj Vr hdec j v = 0) :
    v = (proj Vr hdec r v : V) := by
  set e := LinearEquiv.ofBijective (DirectSum.coeLinearMap Vr) hdec with he
  have hx : e.symm v = DirectSum.of (fun i => Vr i) r (e.symm v r) := by
    ext j
    by_cases hj : j = r
    · subst hj
      rw [DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ hj]
      have := h j hj
      rw [proj_apply] at this
      exact congrArg Subtype.val this
  calc v = e (e.symm v) := (e.apply_symm_apply v).symm
    _ = e (DirectSum.of (fun i => Vr i) r (e.symm v r)) := congrArg e hx
    _ = (e.symm v r : V) := DirectSum.coeLinearMap_of Vr r _
    _ = (proj Vr hdec r v : V) := rfl

lemma proj_comm {G : Type*} (R : G → Module.End ℂ V) (hinv : ∀ i, BosonAntiConc.IsInvariant R (Vr i))
    (g : G) (j : ι) (v : V) :
    (proj Vr hdec j (R g v) : V) = R g (proj Vr hdec j v : V) := by
  have hv : v ∈ ⨆ i, Vr i := by rw [hdec.submodule_iSup_eq_top]; exact Submodule.mem_top
  refine Submodule.iSup_induction Vr
    (motive := fun v => (proj Vr hdec j (R g v) : V) = R g (proj Vr hdec j v : V)) hv ?_ ?_ ?_
  · intro i x hx
    have hgx : R g x ∈ Vr i := hinv i g x hx
    by_cases hij : i = j
    · subst hij
      rw [proj_of_mem_same Vr hdec hgx, proj_of_mem_same Vr hdec hx]
    · rw [proj_of_mem_ne Vr hdec hij hgx, proj_of_mem_ne Vr hdec hij hx]
      simp
  · simp
  · intro x y hx hy
    simp only [map_add, Submodule.coe_add] at hx hy ⊢
    rw [hx, hy]

end proj

end P2M_cc3f70a8

open P2M_cc3f70a8 in
theorem solution {G : Type*} [Group G] {W V : Type*}
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G W) (R : Representation ℂ G V)
    (hρ : IsIrreducibleRep (fun g => ρ g))
    (K : ℕ) (Vr : Fin (K + 1) → Submodule ℂ V)
    (hirr : ∀ r, IsIrreducibleSub (fun g => R g) (Vr r))
    (hineq : ∀ r s, r ≠ s → ¬ SubEquivalent (fun g => R g) (fun g => R g) (Vr r) (Vr s))
    (hdec : DirectSum.IsInternal Vr)
    (T : W →ₗ[ℂ] V) (hT : IsIntertwiner (fun g => ρ g) (fun g => R g) T) (hT0 : T ≠ 0) :
    ∃ r : Fin (K + 1),
      (∀ r' : Fin (K + 1),
          SubEquivalent (fun g => ρ g) (fun g => R g) (⊤ : Submodule ℂ W) (Vr r') → r' = r) ∧
      ∃ Tt : (⊤ : Submodule ℂ W) ≃ₗ[ℂ] Vr r,
        IsEquivariantEquiv (fun g => ρ g) (fun g => R g) Tt ∧
        ∃ c : ℂ, ∀ w : W, T w = c • ((Tt ⟨w, Submodule.mem_top⟩ : Vr r) : V) := by
  have hinv : ∀ i, BosonAntiConc.IsInvariant (fun g => R g) (Vr i) := fun i => (hirr i).2.1
  have hTg : ∀ g w, T (ρ g w) = R g (T w) := by
    intro g w
    have := LinearMap.congr_fun (hT g) w
    simpa using this
  let S : ∀ j, W →ₗ[ℂ] Vr j := fun j => (proj Vr hdec j) ∘ₗ T
  have hS : ∀ j w, S j w = proj Vr hdec j (T w) := fun j w => rfl
  have hSg : ∀ j g w, (S j (ρ g w) : V) = R g (S j w : V) := by
    intro j g w
    rw [hS, hS, hTg]
    exact proj_comm Vr hdec (fun g => R g) hinv g j (T w)
  -- Schur's lemma for `S j`
  have hschur : ∀ j, S j ≠ 0 → Function.Bijective (S j) := by
    intro j hj
    constructor
    · -- injective
      rw [← LinearMap.ker_eq_bot]
      have hker : BosonAntiConc.IsInvariant (fun g => ρ g) (LinearMap.ker (S j)) := by
        intro g w hw
        rw [LinearMap.mem_ker] at hw ⊢
        apply Subtype.ext
        rw [hSg, hw]
        simp
      rcases hρ.2.2 (LinearMap.ker (S j)) le_top hker with h | h
      · exact h
      · exact absurd (LinearMap.ker_eq_top.mp h) hj
    · -- surjective
      let U : Submodule ℂ V := LinearMap.range ((Vr j).subtype ∘ₗ S j)
      have hU : U ≤ Vr j := by
        rintro x ⟨w, rfl⟩
        exact (S j w).2
      have hUinv : BosonAntiConc.IsInvariant (fun g => R g) U := by
        rintro g x ⟨w, rfl⟩
        refine ⟨ρ g w, ?_⟩
        simp only [LinearMap.comp_apply, Submodule.subtype_apply]
        exact hSg j g w
      rcases (hirr j).2.2 U hU hUinv with h | h
      · exfalso
        apply hj
        ext w
        have : ((Vr j).subtype ∘ₗ S j) w ∈ U := ⟨w, rfl⟩
        rw [h] at this
        simpa using this
      · intro y
        have : (y : V) ∈ U := by rw [h]; exact y.2
        obtain ⟨w, hw⟩ := this
        exact ⟨w, Subtype.ext hw⟩
  -- equivariant equivalences built from bijective `S j`
  have hmk : ∀ j (hb : Function.Bijective (S j)),
      IsEquivariantEquiv (fun g => ρ g) (fun g => R g)
        ((LinearEquiv.ofTop (⊤ : Submodule ℂ W) rfl).trans (LinearEquiv.ofBijective (S j) hb)) := by
    intro j hb g x y hxy
    simp only [LinearEquiv.trans_apply, LinearEquiv.ofBijective_apply, LinearEquiv.ofTop_apply]
    rw [hxy]
    exact hSg j g x
  -- find a component where `S` is nonzero
  obtain ⟨w0, hw0⟩ : ∃ w0, T w0 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hT0 (LinearMap.ext hcon)
  obtain ⟨r, hr⟩ : ∃ r, S r ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hw0
    have h0 : ∀ j, proj Vr hdec j (T w0) = 0 := by
      intro j
      have := LinearMap.congr_fun (hcon j) w0
      simpa [hS] using this
    rw [eq_of_proj Vr hdec (r := 0) (v := T w0) (fun j _ => h0 j), h0 0]
    simp
  have hbr := hschur r hr
  have hzero : ∀ j, j ≠ r → S j = 0 := by
    intro j hj
    by_contra hSj
    have hbj := hschur j hSj
    exact hineq r j (Ne.symm hj) (subEquiv_of_top _ _ _ (hmk r hbr) _ (hmk j hbj))
  refine ⟨r, ?_, (LinearEquiv.ofTop (⊤ : Submodule ℂ W) rfl).trans
    (LinearEquiv.ofBijective (S r) hbr), hmk r hbr, 1, ?_⟩
  · rintro r' ⟨f, hf⟩
    by_contra hne
    exact hineq r r' (Ne.symm hne) (subEquiv_of_top _ _ _ (hmk r hbr) f hf)
  · intro w
    simp only [one_smul, LinearEquiv.trans_apply, LinearEquiv.ofBijective_apply,
      LinearEquiv.ofTop_apply]
    rw [hS]
    exact eq_of_proj Vr hdec (fun j hj => by
      have := LinearMap.congr_fun (hzero j hj) w
      simpa [hS] using this)
