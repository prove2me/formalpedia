-- Prove2me | solution 1 for MultiplierAssoc206.Resolution.lemma_8_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:13:20.498397+00:00
-- url     : https://prove2.me/submissions/6ec7f260-5899-4a98-b848-2b701bf9e737

import Mathlib
import Theorems.hex_ca.hex_95.Thm_MultiplierAssoc206_Resolution_lemma_7_5
import Theorems.hex_84.hex_af.Thm_MultiplierAssoc206_Resolution_observation_4_5

open Classical

namespace MultiplierAssoc206.Resolution.R84

open MultiplierAssoc206.Resolution

set_option linter.unusedSectionVars false

theorem mem_star_iff {U V : Type} [Fintype U] [Fintype V] {E : Finset (U × V)} (w : U ⊕ V)
    (e : Edge E) : e ∈ star E w ↔ Incident w e := by
  unfold star; simp only [Finset.mem_filter, Finset.mem_univ, true_and]

section Cols
variable {U V : Type} [Fintype U] [Fintype V] {E : Finset (U × V)} {g n₀ : ℕ}
  (M : IndexMaps E g n₀)

theorem colXY (v0 : V) (c : ℕ) :
    ∃ v : V, ∀ (u : U) (e : Edge E), M.i u + M.j e = c → e.1.2 = v := by
  by_cases h : ∃ (u : U) (e : Edge E), M.i u + M.j e = c
  · obtain ⟨u, e, hue⟩ := h
    refine ⟨e.1.2, fun u' e' h' => ?_⟩
    by_cases hu : u = e.1.1
    · by_cases hu' : u' = e'.1.1
      · have h1 := M.xy_common e
        have h2 := M.xy_common e'
        subst hu; subst hu'
        exact M.cxy_inj (by omega)
      · exfalso
        have := M.xy_own u' e' hu' u e
        have hpe : (u, e) ≠ (u', e') := by
          intro hh
          simp only [Prod.mk.injEq] at hh
          obtain ⟨rfl, rfl⟩ := hh
          exact hu' hu
        exact this hpe (by omega)
    · have := M.xy_own u e hu u' e'
      by_cases hp : (u', e') = (u, e)
      · simp only [Prod.mk.injEq] at hp
        rw [hp.2]
      · exact absurd (by omega) (this hp)
  · exact ⟨v0, fun u e h' => absurd ⟨u, e, h'⟩ h⟩

theorem colYZ (u0 : U) (c : ℕ) :
    ∃ u : U, ∀ (e : Edge E) (v : V), M.j e + M.k v = c → e.1.1 = u := by
  by_cases h : ∃ (e : Edge E) (v : V), M.j e + M.k v = c
  · obtain ⟨e, v, hev⟩ := h
    refine ⟨e.1.1, fun e' v' h' => ?_⟩
    by_cases hv : v = e.1.2
    · by_cases hv' : v' = e'.1.2
      · have h1 := M.yz_common e
        have h2 := M.yz_common e'
        subst hv; subst hv'
        exact M.cyz_inj (by omega)
      · exfalso
        have := M.yz_own e' v' hv' e v
        have hpe : (e, v) ≠ (e', v') := by
          intro hh
          simp only [Prod.mk.injEq] at hh
          obtain ⟨rfl, rfl⟩ := hh
          exact hv' hv
        exact this hpe (by omega)
    · have := M.yz_own e v hv e' v'
      by_cases hp : (e', v') = (e, v)
      · simp only [Prod.mk.injEq] at hp
        rw [hp.1]
      · exact absurd (by omega) (this hp)
  · exact ⟨u0, fun e v h' => absurd ⟨e, v, h'⟩ h⟩

theorem colOuter (u0 : U) (c : ℕ) :
    ∃ w : U ⊕ V, ∀ (u : U) (e : Edge E) (v : V), (u ≠ e.1.1 ∨ v ≠ e.1.2) →
      M.i u + M.j e + M.k v = c → e ∈ star E w := by
  by_cases h : ∃ (u : U) (e : Edge E) (v : V), (u ≠ e.1.1 ∨ v ≠ e.1.2) ∧
      M.i u + M.j e + M.k v = c
  · obtain ⟨u1, e1, v1, hne, hc⟩ := h
    by_cases hd : (M.i u1 : ℤ) - M.i e1.1.1 = 0
    · have hu1 : u1 = e1.1.1 := M.i_inj (by omega)
      have hv1 : v1 ≠ e1.1.2 := hne.resolve_left (not_not.mpr hu1)
      have hdv : (M.k v1 : ℤ) - M.k e1.1.2 ≠ 0 := fun h => hv1 (M.k_inj (by omega))
      refine ⟨Sum.inr e1.1.2, fun u e v _ hc' => ?_⟩
      have := (M.outer_iff u e v u1 e1 v1).1 (by omega)
      simp only [Prod.mk.injEq] at this
      have := (M.diffV_unique v e v1 e1 this.2 (by rw [this.2]; exact hdv)).2
      rw [mem_star_iff]; exact this
    · refine ⟨Sum.inl e1.1.1, fun u e v _ hc' => ?_⟩
      have := (M.outer_iff u e v u1 e1 v1).1 (by omega)
      simp only [Prod.mk.injEq] at this
      have := (M.diffU_unique u e u1 e1 this.1 (by rw [this.1]; exact hd)).2
      rw [mem_star_iff]; exact this
  · exact ⟨Sum.inl u0, fun u e v h1 h2 => absurd ⟨u, e, v, h1, h2⟩ h⟩

end Cols

theorem strip_base {g b x : ℕ} (hg : 0 < g) (hd : g ∣ x) (h1 : b * g ≤ x) (h2 : x < (b + 1) * g) :
    x = b * g := by
  obtain ⟨q, rfl⟩ := hd
  rcases lt_trichotomy q b with h | h | h
  · exfalso
    have : g * (q + 1) ≤ g * b := Nat.mul_le_mul_left g h
    nlinarith
  · subst h; ring
  · exfalso
    have : g * (b + 1) ≤ g * q := Nat.mul_le_mul_left g h
    nlinarith

theorem out_inj {n : ℕ} (Mn : MulEncoding n) (hEx : Mn.IsExact) {c c' : Fin (2 * n)}
    (h : Mn.out c = Mn.out c') : c = c' := by
  by_contra hne
  wlog hlt : c < c' generalizing c c'
  · exact this h.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
  set d := (c : ℕ) with hd
  have hc' := c'.2
  have hcc : (c : ℕ) < c' := hlt
  set a := min d (n - 1) with ha
  set b := d - a with hb
  have han : a < n := by omega
  have hbn : b < n := by omega
  have hval : ∀ (t : ℕ) (ht : t < n),
      bitsVal (fun i : Fin n => decide ((i : ℕ) = t)) = 2 ^ t := by
    intro t ht
    unfold bitsVal
    rw [Finset.sum_eq_single ⟨t, ht⟩]
    · simp
    · intro i _ hi
      have : (i : ℕ) ≠ t := fun h' => hi (Fin.ext h')
      simp [this]
    · simp
  have h1 := hEx.2 (fun i : Fin n => decide ((i : ℕ) = a)) (fun i : Fin n => decide ((i : ℕ) = b)) c
  have h2 := hEx.2 (fun i : Fin n => decide ((i : ℕ) = a)) (fun i : Fin n => decide ((i : ℕ) = b)) c'
  rw [h, h2, hval a han, hval b hbn, ← pow_add] at h1
  have hab : a + b = d := by omega
  rw [hab, Nat.testBit_two_pow_self, Nat.testBit_two_pow_of_ne (by omega)] at h1
  exact absurd h1 (by simp)


section PropS
variable (Mul : (n : ℕ) → MulEncoding n) (n : ℕ) {U V : Type} [Fintype U] [Fintype V]
  {E : Finset (U × V)} {g n₀ : ℕ} (M : IndexMaps E g n₀)

theorem propY_of (α : Edge E → Bool) (e : Edge E) (i : Fin n) (h : M.j e = i) :
    propY n M α i = α e := by
  unfold propY
  have hex : ∃ e, M.j e = (i : ℕ) := ⟨e, h⟩
  rw [dif_pos hex]
  congr 1
  exact M.j_inj ((Classical.choose_spec hex).trans h.symm)

theorem propY_not (α : Edge E → Bool) (i : Fin n) (h : ¬ ∃ e, M.j e = (i : ℕ)) :
    propY n M α i = false := by
  unfold propY; rw [dif_neg h]

theorem consXY (α : Edge E → Bool) :
    ConsistentInputs (restrXY Mul n M) (propX n M) (propY n M α) := by
  constructor
  · intro i b h
    simp only [restrXY, rho, Option.some.injEq] at h
    rw [← h]; rfl
  · intro j b h
    simp only [restrXY, rho] at h
    split_ifs at h with hj
    simp only [Option.some.injEq] at h
    rw [← h]; exact propY_not n M α j hj

theorem consYZ (α : Edge E → Bool) :
    ConsistentInputs (restrYZ Mul n M) (propY n M α) (propZ n M) := by
  constructor
  · intro j b h
    simp only [restrYZ, rho] at h
    split_ifs at h with hj
    simp only [Option.some.injEq] at h
    rw [← h]; exact propY_not n M α j hj
  · intro i b h
    simp only [restrYZ, rho, Option.some.injEq] at h
    rw [← h]; rfl

theorem consXYZ (α : Edge E → Bool) :
    ConsistentInputs (restrXYZ Mul n M) (fun k => propXYWire Mul n M α ((Mul n).out k))
      (fun k => if h : (k : ℕ) < n then propZ n M ⟨k, h⟩ else false) := by
  constructor
  · intro k b h
    simp only [restrXYZ] at h
    simp only [propXYWire, h]
  · intro k b h
    simp only [restrXYZ] at h
    by_cases hk : (k : ℕ) < n
    · rw [dif_pos hk] at h
      simp only [rho, Option.some.injEq] at h
      simp only [dif_pos hk]; rw [← h]; rfl
    · rw [dif_neg hk] at h
      simp only [Option.some.injEq] at h
      simp only [dif_neg hk]; exact h

theorem consXYZ' (α : Edge E → Bool) :
    ConsistentInputs (restrXYZ' Mul n M)
      (fun k => if h : (k : ℕ) < n then propX n M ⟨k, h⟩ else false)
      (fun k => propYZWire Mul n M α ((Mul n).out k)) := by
  constructor
  · intro k b h
    simp only [restrXYZ'] at h
    by_cases hk : (k : ℕ) < n
    · rw [dif_pos hk] at h
      simp only [rho, Option.some.injEq] at h
      simp only [dif_pos hk]; rw [← h]; rfl
    · rw [dif_neg hk] at h
      simp only [Option.some.injEq] at h
      simp only [dif_neg hk]; exact h
  · intro k b h
    simp only [restrXYZ'] at h
    simp only [propYZWire, h]

theorem ppXY_cases (i j : Fin n) :
    (∀ α : Edge E → Bool, partialProduct (propX n M) (propY n M α) i j = false) ∨
    ∃ (u : U) (e : Edge E), M.i u = i ∧ M.j e = j ∧
      ∀ α : Edge E → Bool, partialProduct (propX n M) (propY n M α) i j = α e := by
  unfold partialProduct
  by_cases hx : ∃ u, M.i u = (i : ℕ)
  · by_cases hy : ∃ e, M.j e = (j : ℕ)
    · obtain ⟨u, hu⟩ := hx
      obtain ⟨e, he⟩ := hy
      right
      refine ⟨u, e, hu, he, fun α => ?_⟩
      rw [propY_of n M α e j he]
      simp only [propX]
      have : ∃ u, M.i u = (i : ℕ) := ⟨u, hu⟩
      simp [this]
    · left; intro α; rw [propY_not n M α j hy]; simp
  · left; intro α; simp [propX, hx]

theorem ppYZ_cases (i j : Fin n) :
    (∀ α : Edge E → Bool, partialProduct (propY n M α) (propZ n M) i j = false) ∨
    ∃ (e : Edge E) (v : V), M.j e = i ∧ M.k v = j ∧
      ∀ α : Edge E → Bool, partialProduct (propY n M α) (propZ n M) i j = α e := by
  unfold partialProduct
  by_cases hx : ∃ v, M.k v = (j : ℕ)
  · by_cases hy : ∃ e, M.j e = (i : ℕ)
    · obtain ⟨v, hv⟩ := hx
      obtain ⟨e, he⟩ := hy
      right
      refine ⟨e, v, he, hv, fun α => ?_⟩
      rw [propY_of n M α e i he]
      simp only [propZ]
      have : ∃ v, M.k v = (j : ℕ) := ⟨v, hv⟩
      simp [this]
    · left; intro α; rw [propY_not n M α i hy]; simp
  · left; intro α; simp [propZ, hx]


theorem X_cases (hEx : (Mul n).IsExact) (hg : 1 ≤ g) (sp : IsGSparse g (restrXY Mul n M))
    (v0 : V) (hn : n₀ ≤ n) (k : Fin (2 * n)) :
    (∀ α α' : Edge E → Bool, propXYWire Mul n M α ((Mul n).out k) =
        propXYWire Mul n M α' ((Mul n).out k)) ∨
    ∃ (u : U) (e : Edge E), u ≠ e.1.1 ∧ M.i u + M.j e = k ∧
      ∀ α : Edge E → Bool, propXYWire Mul n M α ((Mul n).out k) = α e := by
  rcases hr : rho Mul n M (.xy ((Mul n).out k)) with _ | b
  swap
  · left; intro α α'; simp only [propXYWire, hr]
  right
  have hex : ∃ c : Fin (2 * n), (Mul n).out c = (Mul n).out k := ⟨k, rfl⟩
  have hch : Classical.choose hex = k := out_inj _ hEx (Classical.choose_spec hex)
  have hr2 : rhoInnerXY M (k : ℕ) = none := by
    rw [← hr]; simp only [rho]; rw [dif_pos hex, hch]
  unfold rhoInnerXY at hr2
  split_ifs at hr2 with h1 h2 h3
  obtain ⟨u, e, hue, hcol⟩ := h3
  refine ⟨u, e, hue, hcol, fun α => ?_⟩
  have hval : propXYWire Mul n M α ((Mul n).out k) =
      (Mul n).fn ((Mul n).out k) (propX n M) (propY n M α) := by simp only [propXYWire, hr]
  rw [hval]
  have hdvd : g ∣ (k : ℕ) := hcol ▸ dvd_add (M.i_dvd u) (M.j_dvd e)
  have hk' : (k : ℕ) / g * g + 0 < 2 * n := by rw [Nat.div_mul_cancel hdvd]; simpa using k.2
  have obs := observation_4_5 (Mul n) hEx g hg (restrXY Mul n M) sp (propX n M) (propY n M α)
    (consXY Mul n M α) ((k : ℕ) / g) 0 (by omega) hk'
  have hfin : (⟨(k : ℕ) / g * g + 0, hk'⟩ : Fin (2 * n)) = k :=
    Fin.ext (by simp [Nat.div_mul_cancel hdvd])
  rw [hfin, Nat.div_mul_cancel hdvd] at obs
  rw [obs]
  have hlt := M.lt_n₀ u e v0
  have hiu : M.i u < n := by omega
  have hje : M.j e < n := by omega
  have key : ∀ p : Fin n × Fin n, ((p.1 : ℕ) + p.2 = k ∧
      partialProduct (propX n M) (propY n M α) p.1 p.2 = true) ↔
      (p = (⟨M.i u, hiu⟩, ⟨M.j e, hje⟩) ∧ α e = true) := by
    intro p
    constructor
    · rintro ⟨hc, hpp⟩
      rcases ppXY_cases n M p.1 p.2 with h0 | ⟨u', e', hu', he', hv⟩
      · rw [h0] at hpp; exact absurd hpp (by simp)
      · rw [hv] at hpp
        have : (u', e') = (u, e) := by
          by_contra hne
          exact M.xy_own u e hue u' e' hne (by omega)
        simp only [Prod.mk.injEq] at this
        obtain ⟨rfl, rfl⟩ := this
        exact ⟨Prod.ext (Fin.ext hu'.symm) (Fin.ext he'.symm), hpp⟩
    · rintro ⟨rfl, hα⟩
      refine ⟨by simp [hcol], ?_⟩
      rcases ppXY_cases n M ⟨M.i u, hiu⟩ ⟨M.j e, hje⟩ with h0 | ⟨u', e', hu', he', hv⟩
      · exfalso
        have := h0 α
        simp only [partialProduct, propY_of n M α e ⟨M.j e, hje⟩ rfl, hα, propX] at this
        simp at this
      · rw [hv]; have : e' = e := M.j_inj he'; rw [this]; exact hα
  unfold columnCount
  by_cases hα : α e = true
  · have : (Finset.univ.filter fun p : Fin n × Fin n => (p.1 : ℕ) + p.2 = k ∧
        partialProduct (propX n M) (propY n M α) p.1 p.2 = true) =
        {(⟨M.i u, hiu⟩, ⟨M.j e, hje⟩)} := by
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rw [key]; simp [hα]
    rw [this, hα]; simp
  · have : (Finset.univ.filter fun p : Fin n × Fin n => (p.1 : ℕ) + p.2 = k ∧
        partialProduct (propX n M) (propY n M α) p.1 p.2 = true) = ∅ := by
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      rw [key]; simp [hα]
    rw [this]; simp only [Bool.not_eq_true] at hα; rw [hα]; simp

theorem Y_cases (hEx : (Mul n).IsExact) (hg : 1 ≤ g) (sp : IsGSparse g (restrYZ Mul n M))
    (u0 : U) (hn : n₀ ≤ n) (k : Fin (2 * n)) :
    (∀ α α' : Edge E → Bool, propYZWire Mul n M α ((Mul n).out k) =
        propYZWire Mul n M α' ((Mul n).out k)) ∨
    ∃ (e : Edge E) (v : V), v ≠ e.1.2 ∧ M.j e + M.k v = k ∧
      ∀ α : Edge E → Bool, propYZWire Mul n M α ((Mul n).out k) = α e := by
  rcases hr : rho Mul n M (.yz ((Mul n).out k)) with _ | b
  swap
  · left; intro α α'; simp only [propYZWire, hr]
  right
  have hex : ∃ c : Fin (2 * n), (Mul n).out c = (Mul n).out k := ⟨k, rfl⟩
  have hch : Classical.choose hex = k := out_inj _ hEx (Classical.choose_spec hex)
  have hr2 : rhoInnerYZ M (k : ℕ) = none := by
    rw [← hr]; simp only [rho]; rw [dif_pos hex, hch]
  unfold rhoInnerYZ at hr2
  split_ifs at hr2 with h1 h2 h3
  obtain ⟨e, v, hve, hcol⟩ := h3
  refine ⟨e, v, hve, hcol, fun α => ?_⟩
  have hval : propYZWire Mul n M α ((Mul n).out k) =
      (Mul n).fn ((Mul n).out k) (propY n M α) (propZ n M) := by simp only [propYZWire, hr]
  rw [hval]
  have hdvd : g ∣ (k : ℕ) := hcol ▸ dvd_add (M.j_dvd e) (M.k_dvd v)
  have hk' : (k : ℕ) / g * g + 0 < 2 * n := by rw [Nat.div_mul_cancel hdvd]; simpa using k.2
  have obs := observation_4_5 (Mul n) hEx g hg (restrYZ Mul n M) sp (propY n M α) (propZ n M)
    (consYZ Mul n M α) ((k : ℕ) / g) 0 (by omega) hk'
  have hfin : (⟨(k : ℕ) / g * g + 0, hk'⟩ : Fin (2 * n)) = k :=
    Fin.ext (by simp [Nat.div_mul_cancel hdvd])
  rw [hfin, Nat.div_mul_cancel hdvd] at obs
  rw [obs]
  have hlt := M.lt_n₀ u0 e v
  have hje : M.j e < n := by omega
  have hkv : M.k v < n := by omega
  have key : ∀ p : Fin n × Fin n, ((p.1 : ℕ) + p.2 = k ∧
      partialProduct (propY n M α) (propZ n M) p.1 p.2 = true) ↔
      (p = (⟨M.j e, hje⟩, ⟨M.k v, hkv⟩) ∧ α e = true) := by
    intro p
    constructor
    · rintro ⟨hc, hpp⟩
      rcases ppYZ_cases n M p.1 p.2 with h0 | ⟨e', v', he', hv', hval'⟩
      · rw [h0] at hpp; exact absurd hpp (by simp)
      · rw [hval'] at hpp
        have : (e', v') = (e, v) := by
          by_contra hne
          exact M.yz_own e v hve e' v' hne (by omega)
        simp only [Prod.mk.injEq] at this
        obtain ⟨rfl, rfl⟩ := this
        exact ⟨Prod.ext (Fin.ext he'.symm) (Fin.ext hv'.symm), hpp⟩
    · rintro ⟨rfl, hα⟩
      refine ⟨by simp [hcol], ?_⟩
      rcases ppYZ_cases n M ⟨M.j e, hje⟩ ⟨M.k v, hkv⟩ with h0 | ⟨e', v', he', hv', hval'⟩
      · exfalso
        have := h0 α
        simp only [partialProduct, propY_of n M α e ⟨M.j e, hje⟩ rfl, hα, propZ] at this
        simp at this
      · rw [hval']; have : e' = e := M.j_inj he'; rw [this]; exact hα
  unfold columnCount
  by_cases hα : α e = true
  · have : (Finset.univ.filter fun p : Fin n × Fin n => (p.1 : ℕ) + p.2 = k ∧
        partialProduct (propY n M α) (propZ n M) p.1 p.2 = true) =
        {(⟨M.j e, hje⟩, ⟨M.k v, hkv⟩)} := by
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rw [key]; simp [hα]
    rw [this, hα]; simp
  · have : (Finset.univ.filter fun p : Fin n × Fin n => (p.1 : ℕ) + p.2 = k ∧
        partialProduct (propY n M α) (propZ n M) p.1 p.2 = true) = ∅ := by
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      rw [key]; simp [hα]
    rw [this]; simp only [Bool.not_eq_true] at hα; rw [hα]; simp

end PropS


theorem columnCount_congr {N : ℕ} (x y x' y' : Fin N → Bool) (c : ℕ)
    (h : ∀ i j : Fin N, (i : ℕ) + j = c → partialProduct x y i j = partialProduct x' y' i j) :
    columnCount x y c = columnCount x' y' c := by
  unfold columnCount
  congr 1
  apply Finset.filter_congr
  intro p _
  constructor
  · rintro ⟨hc, hp⟩; exact ⟨hc, (h p.1 p.2 hc) ▸ hp⟩
  · rintro ⟨hc, hp⟩; exact ⟨hc, (h p.1 p.2 hc).symm ▸ hp⟩

section MainS
variable (Mul : (n : ℕ) → MulEncoding n) (n : ℕ) {U V : Type} [Fintype U] [Fintype V]
  {E : Finset (U × V)} {g n₀ : ℕ} (M : IndexMaps E g n₀)

theorem ppXYZ_agree (hEx : (Mul n).IsExact) (hg : 1 ≤ g) (sp : IsGSparse g (restrXY Mul n M))
    (v0 : V) (hn : n₀ ≤ n) (c : ℕ) (w' : U ⊕ V)
    (hw' : ∀ (u : U) (e : Edge E) (v : V), (u ≠ e.1.1 ∨ v ≠ e.1.2) →
      M.i u + M.j e + M.k v = c → e ∈ star E w')
    (α α' : Edge E → Bool) (h : ∀ e ∈ star E w', α e = α' e) (k l : Fin (2 * n))
    (hkl : g ∣ ((k : ℕ) + l) → (k : ℕ) + l = c) :
    partialProduct (fun k => propXYWire Mul n M α ((Mul n).out k))
        (fun k => if h : (k : ℕ) < n then propZ n M ⟨k, h⟩ else false) k l =
      partialProduct (fun k => propXYWire Mul n M α' ((Mul n).out k))
        (fun k => if h : (k : ℕ) < n then propZ n M ⟨k, h⟩ else false) k l := by
  unfold partialProduct
  beta_reduce
  by_cases hz : ∃ v, (l : ℕ) < n ∧ M.k v = l
  · obtain ⟨v, hl, hv⟩ := hz
    rcases X_cases Mul n M hEx hg sp v0 hn k with hc | ⟨u, e, hue, hcol, hval⟩
    · rw [hc α α']
    · rw [hval α, hval α']
      have hd : g ∣ ((k : ℕ) + l) := by
        rw [← hcol, ← hv]; exact dvd_add (dvd_add (M.i_dvd u) (M.j_dvd e)) (M.k_dvd v)
      have := hkl hd
      rw [h e (hw' u e v (Or.inl hue) (by omega))]
  · have : (if h : (l : ℕ) < n then propZ n M ⟨l, h⟩ else false) = false := by
      split_ifs with hl
      · simp only [propZ, decide_eq_false_iff_not]; exact fun ⟨v, hv⟩ => hz ⟨v, hl, hv⟩
      · rfl
    simp [this]

theorem ppXYZ'_agree (hEx : (Mul n).IsExact) (hg : 1 ≤ g) (sp : IsGSparse g (restrYZ Mul n M))
    (u0 : U) (hn : n₀ ≤ n) (c : ℕ) (w' : U ⊕ V)
    (hw' : ∀ (u : U) (e : Edge E) (v : V), (u ≠ e.1.1 ∨ v ≠ e.1.2) →
      M.i u + M.j e + M.k v = c → e ∈ star E w')
    (α α' : Edge E → Bool) (h : ∀ e ∈ star E w', α e = α' e) (k l : Fin (2 * n))
    (hkl : g ∣ ((k : ℕ) + l) → (k : ℕ) + l = c) :
    partialProduct (fun k => if h : (k : ℕ) < n then propX n M ⟨k, h⟩ else false)
        (fun k => propYZWire Mul n M α ((Mul n).out k)) k l =
      partialProduct (fun k => if h : (k : ℕ) < n then propX n M ⟨k, h⟩ else false)
        (fun k => propYZWire Mul n M α' ((Mul n).out k)) k l := by
  unfold partialProduct
  beta_reduce
  by_cases hz : ∃ u, (k : ℕ) < n ∧ M.i u = k
  · obtain ⟨u, hk, hu⟩ := hz
    rcases Y_cases Mul n M hEx hg sp u0 hn l with hc | ⟨e, v, hve, hcol, hval⟩
    · rw [hc α α']
    · rw [hval α, hval α']
      have hd : g ∣ ((k : ℕ) + l) := by
        rw [← hcol, ← hu]; exact dvd_add (M.i_dvd u) (dvd_add (M.j_dvd e) (M.k_dvd v))
      have := hkl hd
      rw [h e (hw' u e v (Or.inr hve) (by omega))]
  · have : (if h : (k : ℕ) < n then propX n M ⟨k, h⟩ else false) = false := by
      split_ifs with hk
      · simp only [propX, decide_eq_false_iff_not]; exact fun ⟨u, hu⟩ => hz ⟨u, hk, hu⟩
      · rfl
    simp [this]

theorem fun_xy (hMul : StripLocal Mul) (hg : 1 ≤ g) (sp : IsGSparse g (restrXY Mul n M))
    (v0 : V) (w : (Mul n).W) : ∃ v : V, FunOf (varFun Mul n M (.xy w)) (star E (Sum.inr v)) := by
  rcases hr : rho Mul n M (.xy w) with _ | b0
  swap
  · exact ⟨v0, fun α α' _ => by simp only [varFun, propagate, propXYWire, hr]⟩
  obtain ⟨b, hb⟩ := hMul.2.2 n g hg _ sp w
  obtain ⟨v, hv⟩ := colXY M v0 (b * g)
  refine ⟨v, fun α α' hαα => ?_⟩
  simp only [varFun, propagate, propXYWire, hr]
  apply hb _ _ _ _ (consXY Mul n M α) (consXY Mul n M α')
  intro i j hin
  rcases ppXY_cases n M i j with h0 | ⟨u, e, hi, hj, hval⟩
  · rw [h0, h0]
  · rw [hval, hval]
    apply hαα
    rw [mem_star_iff]
    apply hv u e
    rw [hi, hj]
    refine strip_base (by omega) ?_ hin.1 hin.2
    rw [← hi, ← hj]; exact dvd_add (M.i_dvd u) (M.j_dvd e)

theorem fun_yz (hMul : StripLocal Mul) (hg : 1 ≤ g) (sp : IsGSparse g (restrYZ Mul n M))
    (u0 : U) (w : (Mul n).W) : ∃ u : U, FunOf (varFun Mul n M (.yz w)) (star E (Sum.inl u)) := by
  rcases hr : rho Mul n M (.yz w) with _ | b0
  swap
  · exact ⟨u0, fun α α' _ => by simp only [varFun, propagate, propYZWire, hr]⟩
  obtain ⟨b, hb⟩ := hMul.2.2 n g hg _ sp w
  obtain ⟨u, hu⟩ := colYZ M u0 (b * g)
  refine ⟨u, fun α α' hαα => ?_⟩
  simp only [varFun, propagate, propYZWire, hr]
  apply hb _ _ _ _ (consYZ Mul n M α) (consYZ Mul n M α')
  intro i j hin
  rcases ppYZ_cases n M i j with h0 | ⟨e, v, hi, hj, hval⟩
  · rw [h0, h0]
  · rw [hval, hval]
    apply hαα
    rw [mem_star_iff]
    apply hu e v
    rw [hi, hj]
    refine strip_base (by omega) ?_ hin.1 hin.2
    rw [← hi, ← hj]; exact dvd_add (M.j_dvd e) (M.k_dvd v)

theorem fun_xyz (hMul : StripLocal Mul) (hg : 1 ≤ g) (sp : IsGSparse g (restrXY Mul n M))
    (spo : IsGSparse g (restrXYZ Mul n M)) (u0 : U) (v0 : V) (hn : n₀ ≤ n)
    (w : (Mul (2 * n)).W) : ∃ w' : U ⊕ V, FunOf (varFun Mul n M (.xy_z w)) (star E w') := by
  obtain ⟨b, hb⟩ := hMul.2.2 (2 * n) g hg _ spo w
  obtain ⟨w', hw'⟩ := colOuter M u0 (b * g)
  refine ⟨w', fun α α' h => ?_⟩
  simp only [varFun, propagate, propXYZWire]
  apply hb _ _ _ _ (consXYZ Mul n M α) (consXYZ Mul n M α')
  intro k l hin
  exact ppXYZ_agree Mul n M (hMul.1 n) hg sp v0 hn (b * g) w' hw' α α' h k l
    (fun hd => strip_base (by omega) hd hin.1 hin.2)

theorem fun_xyz' (hMul : StripLocal Mul) (hg : 1 ≤ g) (sp : IsGSparse g (restrYZ Mul n M))
    (spo : IsGSparse g (restrXYZ' Mul n M)) (u0 : U) (hn : n₀ ≤ n)
    (w : (Mul (2 * n)).W) : ∃ w' : U ⊕ V, FunOf (varFun Mul n M (.x_yz w)) (star E w') := by
  obtain ⟨b, hb⟩ := hMul.2.2 (2 * n) g hg _ spo w
  obtain ⟨w', hw'⟩ := colOuter M u0 (b * g)
  refine ⟨w', fun α α' h => ?_⟩
  simp only [varFun, propagate, propXYZ'Wire]
  apply hb _ _ _ _ (consXYZ' Mul n M α) (consXYZ' Mul n M α')
  intro k l hin
  exact ppXYZ'_agree Mul n M (hMul.1 n) hg sp u0 hn (b * g) w' hw' α α' h k l
    (fun hd => strip_base (by omega) hd hin.1 hin.2)

theorem fun_e (hMul : StripLocal Mul) (hg : 1 ≤ g) (sp : IsGSparse g (restrXY Mul n M))
    (sp' : IsGSparse g (restrYZ Mul n M))
    (spo : IsGSparse g (restrXYZ Mul n M)) (spo' : IsGSparse g (restrXYZ' Mul n M))
    (u0 : U) (v0 : V) (hn : n₀ ≤ n) (i : Fin (4 * n)) :
    ∃ w' : U ⊕ V, FunOf (varFun Mul n M (.e i)) (star E w') := by
  by_cases hi : (i : ℕ) = M.K
  · exact ⟨Sum.inl u0, fun α α' _ => by simp only [varFun, propagate, rho, if_pos hi]⟩
  obtain ⟨w', hw'⟩ := colOuter M u0 ((i : ℕ) / g * g)
  refine ⟨w', fun α α' h => ?_⟩
  simp only [varFun, propagate, rho, if_neg hi]
  have hk : (i : ℕ) / g * g + (i : ℕ) % g < 2 * (2 * n) := by
    rw [Nat.div_add_mod']; have := i.2; omega
  have hfin : ∀ hh : (i : ℕ) < 2 * (2 * n),
      (⟨(i : ℕ), hh⟩ : Fin (2 * (2 * n))) = ⟨(i : ℕ) / g * g + (i : ℕ) % g, hk⟩ :=
    fun hh => Fin.ext (by simp [Nat.div_add_mod'])
  have ht : (i : ℕ) % g < g := Nat.mod_lt _ (by omega)
  congr 1
  · simp only [propXYZWire]
    rw [hfin]
    rw [observation_4_5 (Mul (2 * n)) (hMul.1 (2 * n)) g hg _ spo _ _ (consXYZ Mul n M α) _ _ ht hk,
      observation_4_5 (Mul (2 * n)) (hMul.1 (2 * n)) g hg _ spo _ _ (consXYZ Mul n M α') _ _ ht hk]
    congr 1
    apply columnCount_congr
    intro k l hkl
    exact ppXYZ_agree Mul n M (hMul.1 n) hg sp v0 hn _ w' hw' α α' h k l (fun _ => hkl)
  · simp only [propXYZ'Wire]
    rw [hfin]
    rw [observation_4_5 (Mul (2 * n)) (hMul.1 (2 * n)) g hg _ spo' _ _ (consXYZ' Mul n M α) _ _ ht hk,
      observation_4_5 (Mul (2 * n)) (hMul.1 (2 * n)) g hg _ spo' _ _ (consXYZ' Mul n M α') _ _ ht hk]
    congr 1
    apply columnCount_congr
    intro k l hkl
    exact ppXYZ'_agree Mul n M (hMul.1 n) hg sp' u0 hn _ w' hw' α α' h k l (fun _ => hkl)

end MainS

end MultiplierAssoc206.Resolution.R84

open MultiplierAssoc206.Resolution

theorem solution (Mul : (n : ℕ) → MulEncoding n) (hMul : StripLocal Mul)
    (m : ℕ) {U V : Type} [Fintype U] [Fintype V] (hU : Fintype.card U = m + 1)
    (hV : Fintype.card V = m) (E : Finset (U × V)) (hE : NoIsolated E)
    {n₀ : ℕ} (M : IndexMaps E (stripWidth m) n₀) (n : ℕ) (hn : n₀ ≤ n) :
    (∀ q : AVar Mul n, IsWireOrMiter q →
      IsConstFn (varFun Mul n M q) ∨ IsEdgeLocal (varFun Mul n M q) ∨
        ∃ w : U ⊕ V, IsStarLocalAt (varFun Mul n M q) w) ∧
    (∀ w : (Mul n).W, ∃ v : V, FunOf (varFun Mul n M (.xy w)) (star E (Sum.inr v))) ∧
    (∀ w : (Mul n).W, ∃ u : U, FunOf (varFun Mul n M (.yz w)) (star E (Sum.inl u))) := by
  obtain ⟨hspXY, hspYZ, hspXYZ, hspXYZ'⟩ := (lemma_7_5 Mul hMul m hU hV E hE M n hn).2.2
  have hg : 1 ≤ stripWidth m := by unfold stripWidth; omega
  have hUne : Nonempty U := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨u0⟩ := hUne
  obtain ⟨e0, _⟩ := hE (Sum.inl u0)
  have classify : ∀ (F : (Edge E → Bool) → Bool) (w : U ⊕ V), FunOf F (star E w) →
      IsConstFn F ∨ IsEdgeLocal F ∨ ∃ w, IsStarLocalAt F w := by
    intro F w hF
    by_cases hc : IsConstFn F
    · exact Or.inl hc
    by_cases he : IsEdgeLocal F
    · exact Or.inr (Or.inl he)
    exact Or.inr (Or.inr ⟨w, hc, he, hF⟩)
  refine ⟨?_, fun w => R84.fun_xy Mul n M hMul hg hspXY e0.1.2 w,
    fun w => R84.fun_yz Mul n M hMul hg hspYZ u0 w⟩
  intro q hq
  cases q with
  | x i => simp [IsWireOrMiter] at hq
  | y i => simp [IsWireOrMiter] at hq
  | z i => simp [IsWireOrMiter] at hq
  | xy w =>
      obtain ⟨v, hv⟩ := R84.fun_xy Mul n M hMul hg hspXY e0.1.2 w
      exact classify _ _ hv
  | yz w =>
      obtain ⟨u, hu⟩ := R84.fun_yz Mul n M hMul hg hspYZ u0 w
      exact classify _ _ hu
  | xy_z w =>
      obtain ⟨w', hw'⟩ := R84.fun_xyz Mul n M hMul hg hspXY hspXYZ u0 e0.1.2 hn w
      exact classify _ _ hw'
  | x_yz w =>
      obtain ⟨w', hw'⟩ := R84.fun_xyz' Mul n M hMul hg hspYZ hspXYZ' u0 hn w
      exact classify _ _ hw'
  | e i =>
      obtain ⟨w', hw'⟩ := R84.fun_e Mul n M hMul hg hspXY hspYZ hspXYZ hspXYZ' u0 e0.1.2 hn i
      exact classify _ _ hw'
