-- Prove2me | solution 1 for ChanTomoPT.lemma_7_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:29:03.449777+00:00
-- url     : https://prove2.me/submissions/502344d0-87cd-4419-9f8f-e0522b7cd8b5

import Mathlib

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

namespace CT72

open Finset

variable {d m k : ℕ}

def tpow (m : ℕ) (v : Fin d → ℂ) : (Fin m → Fin d) → ℂ := fun y => ∏ l, v (y l)

lemma alt_sum (R : Finset (Fin m)) :
    ∑ ε ∈ (univ : Finset (Finset (Fin m))).filter (fun ε => R ⊆ ε), ((-1 : ℂ) ^ (m - ε.card)) =
      if R = univ then 1 else 0 := by
  have h1 : ∑ ε ∈ (univ : Finset (Finset (Fin m))).filter (fun ε => R ⊆ ε), ((-1 : ℂ) ^ (m - ε.card)) =
      ∑ t ∈ (univ \ R).powerset, ((-1 : ℂ) ^ t.card) := by
    apply Finset.sum_nbij' (fun ε => univ \ ε) (fun t => univ \ t)
    · intro ε hε
      simp only [mem_filter, mem_univ, true_and] at hε
      simp only [mem_powerset]
      exact sdiff_subset_sdiff (subset_refl _) hε
    · intro t ht
      simp only [mem_powerset] at ht
      simp only [mem_filter, mem_univ, true_and]
      intro x hx
      simp only [mem_sdiff, mem_univ, true_and]
      intro hxt
      have := ht hxt
      simp only [mem_sdiff, mem_univ, true_and] at this
      exact this hx
    · intro ε _
      simp
    · intro t _
      simp
    · intro ε _
      rw [card_univ_sdiff, Fintype.card_fin]
  rw [h1]
  have h2 : ∑ t ∈ (univ \ R).powerset, ((-1 : ℂ) ^ t.card) =
      ((∑ t ∈ (univ \ R).powerset, ((-1 : ℤ) ^ t.card) : ℤ) : ℂ) := by push_cast; rfl
  rw [h2, Finset.sum_powerset_neg_one_pow_card]
  by_cases hR : R = univ
  · subst hR; simp
  · have : univ \ R ≠ ∅ := by
      intro h
      apply hR
      rw [sdiff_eq_empty_iff_subset] at h
      exact eq_univ_of_forall (fun x => h (mem_univ x))
    simp [this, hR]

lemma polar (v : Fin m → Fin d → ℂ) (y : Fin m → Fin d) :
    ∑ ε : Finset (Fin m), (-1 : ℂ) ^ (m - ε.card) * tpow m (∑ l ∈ ε, v l) y =
      ∑ π : Equiv.Perm (Fin m), ∏ l, v (π l) (y l) := by
  have e1 : ∀ ε : Finset (Fin m), tpow m (∑ l ∈ ε, v l) y =
      ∑ f : Fin m → Fin m, (if univ.image f ⊆ ε then 1 else 0) * ∏ l, v (f l) (y l) := by
    intro ε
    simp only [tpow, Finset.sum_apply]
    rw [Finset.prod_univ_sum]
    have hp : Fintype.piFinset (fun _ : Fin m => ε) = univ.filter (fun f : Fin m → Fin m => univ.image f ⊆ ε) := by
      ext f
      simp only [Fintype.mem_piFinset, mem_filter, mem_univ, true_and]
      constructor
      · intro h x hx
        rw [mem_image] at hx
        obtain ⟨a, _, rfl⟩ := hx
        exact h a
      · intro h a
        exact h (mem_image_of_mem f (mem_univ a))
    rw [hp, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro f _
    split_ifs <;> simp
  simp only [e1, Finset.mul_sum]
  rw [Finset.sum_comm]
  have e2 : ∀ f : Fin m → Fin m, ∑ ε : Finset (Fin m), (-1 : ℂ) ^ (m - ε.card) *
      ((if univ.image f ⊆ ε then 1 else 0) * ∏ l, v (f l) (y l)) =
      (if univ.image f = univ then 1 else 0) * ∏ l, v (f l) (y l) := by
    intro f
    rw [← alt_sum (univ.image f), Finset.sum_mul, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro ε _
    split_ifs <;> ring
  simp only [e2]
  -- reindex the surjective maps by permutations
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun f : Fin m → Fin m => univ.image f = univ)]
  have hz : ∑ f ∈ univ.filter (fun f : Fin m → Fin m => ¬ univ.image f = univ),
      (if univ.image f = univ then (1 : ℂ) else 0) * ∏ l, v (f l) (y l) = 0 := by
    apply Finset.sum_eq_zero
    intro f hf
    rw [mem_filter] at hf
    rw [if_neg hf.2, zero_mul]
  rw [hz, add_zero]
  have hsurj : ∀ f : Fin m → Fin m, univ.image f = univ ↔ Function.Bijective f := by
    intro f
    constructor
    · intro h
      have hs : Function.Surjective f := by
        intro b
        have : b ∈ univ.image f := by rw [h]; exact mem_univ b
        rw [mem_image] at this
        obtain ⟨a, _, ha⟩ := this
        exact ⟨a, ha⟩
      exact ⟨Finite.injective_iff_surjective.mpr hs, hs⟩
    · intro h
      apply eq_univ_of_forall
      intro b
      obtain ⟨a, ha⟩ := h.2 b
      exact mem_image.mpr ⟨a, mem_univ a, ha⟩
  symm
  apply Finset.sum_nbij' (fun π : Equiv.Perm (Fin m) => (π : Fin m → Fin m))
    (fun f => if h : Function.Bijective f then Equiv.ofBijective f h else 1)
  · intro π _
    simp only [mem_filter, mem_univ, true_and]
    exact (hsurj π).mpr π.bijective
  · intro f _
    exact mem_univ _
  · intro π _
    rw [dif_pos π.bijective]
    ext x
    rfl
  · intro f hf
    simp only [mem_filter, mem_univ, true_and] at hf
    rw [dif_pos ((hsurj f).mp hf)]
    rfl
  · intro π _
    rw [if_pos ((hsurj π).mpr π.bijective), one_mul]

end CT72


namespace CT72

open Finset

variable {d m k : ℕ}

def msOf (σ : Fin m → Fin k) : Sym (Fin k) m := ⟨univ.val.map σ, by simp⟩

lemma msOf_comp (σ : Fin m → Fin k) (π : Equiv.Perm (Fin m)) : msOf (σ ∘ π) = msOf σ := by
  apply Subtype.ext
  simp only [msOf]
  rw [← Multiset.map_map, Multiset.map_univ_val_equiv]

lemma msOf_surj (α : Sym (Fin k) m) : ∃ σ : Fin m → Fin k, msOf σ = α := by
  have hl : α.1.toList.length = m := by rw [Multiset.length_toList]; exact α.2
  refine ⟨fun i => α.1.toList.get (Fin.cast hl.symm i), ?_⟩
  apply Subtype.ext
  simp only [msOf, Fin.univ_val_map]
  rw [← List.ofFn_congr hl, List.ofFn_get, Multiset.coe_toList]

lemma prod_msOf (a : Fin k → ℂ) (σ : Fin m → Fin k) :
    (Multiset.map a (msOf σ).1).prod = ∏ l, a (σ l) := by
  simp only [msOf, Multiset.map_map]
  rw [Finset.prod_eq_multiset_prod]
  rfl

theorem finrank_tpow (Pi0 : Submodule ℂ (Fin d → ℂ)) (hm : 0 < m) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range fun ψ : Pi0 => tpow m (ψ : Fin d → ℂ))) =
      (Module.finrank ℂ Pi0 + m - 1).choose m := by
  set k := Module.finrank ℂ Pi0 with hk
  set b : Module.Basis (Fin k) ℂ Pi0 := Module.finBasis ℂ Pi0 with hb
  set bv : Fin k → Fin d → ℂ := fun i => (b i : Fin d → ℂ) with hbv
  set Bt : (Fin m → Fin k) → (Fin m → Fin d) → ℂ := fun σ y => ∏ l, bv (σ l) (y l) with hBt
  set Sa : Sym (Fin k) m → (Fin m → Fin d) → ℂ :=
    fun α => ∑ σ ∈ univ.filter (fun σ => msOf σ = α), Bt σ with hSa
  set T := Submodule.span ℂ (Set.range fun ψ : Pi0 => tpow m (ψ : Fin d → ℂ)) with hTdef
  have hT : T = Submodule.span ℂ (Set.range Sa) := by
    apply le_antisymm
    · rw [hTdef, Submodule.span_le]
      rintro _ ⟨ψ, rfl⟩
      have hψ : (ψ : Fin d → ℂ) = ∑ i, b.repr ψ i • bv i := by
        have h2 := congrArg (fun v : Pi0 => (v : Fin d → ℂ)) (b.sum_repr ψ)
        simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
        exact h2.symm
      have e : tpow m (ψ : Fin d → ℂ) = ∑ α, (Multiset.map (b.repr ψ) α.1).prod • Sa α := by
        funext y
        simp only [tpow, hψ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Fintype.prod_sum, ← Finset.sum_fiberwise univ msOf]
        apply Finset.sum_congr rfl
        intro α _
        simp only [hSa, hBt, Finset.sum_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro σ hσ
        rw [mem_filter] at hσ
        rw [Finset.prod_mul_distrib, ← hσ.2, prod_msOf]
      show tpow m (ψ : Fin d → ℂ) ∈ _
      rw [e]
      exact Submodule.sum_mem _ (fun α _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, rfl⟩))
    · rw [Submodule.span_le]
      rintro _ ⟨α, rfl⟩
      have hP : ∀ σ : Fin m → Fin k, (fun y => ∑ π : Equiv.Perm (Fin m), Bt (σ ∘ π) y) ∈ T := by
        intro σ
        have e : (fun y => ∑ π : Equiv.Perm (Fin m), Bt (σ ∘ π) y) =
            ∑ ε : Finset (Fin m), ((-1 : ℂ) ^ (m - ε.card)) •
              tpow m ((∑ l ∈ ε, b (σ l) : Pi0) : Fin d → ℂ) := by
          funext y
          rw [Finset.sum_apply]
          simp only [Pi.smul_apply, smul_eq_mul, Submodule.coe_sum]
          rw [polar (fun l => bv (σ l)) y]
          rfl
        rw [e]
        exact Submodule.sum_mem _ (fun ε _ => Submodule.smul_mem _ _
          (Submodule.subset_span ⟨∑ l ∈ ε, b (σ l), rfl⟩))
      have hsum : ∑ σ ∈ univ.filter (fun σ => msOf σ = α),
          (fun y => ∑ π : Equiv.Perm (Fin m), Bt (σ ∘ π) y) = ((Nat.factorial m : ℕ) : ℂ) • Sa α := by
        funext y
        rw [Finset.sum_apply, Finset.sum_comm]
        have inner : ∀ π : Equiv.Perm (Fin m), ∑ σ ∈ univ.filter (fun σ => msOf σ = α), Bt (σ ∘ π) y =
            Sa α y := by
          intro π
          simp only [hSa, Finset.sum_apply]
          apply Finset.sum_nbij' (fun σ => σ ∘ π) (fun σ => σ ∘ π.symm)
          · intro σ hσ
            simp only [mem_filter, mem_univ, true_and] at hσ ⊢
            rw [msOf_comp]; exact hσ
          · intro σ hσ
            simp only [mem_filter, mem_univ, true_and] at hσ ⊢
            rw [msOf_comp]; exact hσ
          · intro σ _; funext l; simp
          · intro σ _; funext l; simp
          · intro σ _; rfl
        simp only [inner, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
          Pi.smul_apply, nsmul_eq_mul, smul_eq_mul]
      have hfac : ((Nat.factorial m : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m).ne'
      have : Sa α = (((Nat.factorial m : ℕ) : ℂ))⁻¹ •
          ∑ σ ∈ univ.filter (fun σ => msOf σ = α),
            (fun y => ∑ π : Equiv.Perm (Fin m), Bt (σ ∘ π) y) := by
        rw [hsum, smul_smul, inv_mul_cancel₀ hfac, one_smul]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.sum_mem _ (fun σ _ => hP σ))
  -- linear independence of the symmetrized tensors
  set F : (Fin k → ℂ) →ₗ[ℂ] (Fin d → ℂ) := Pi0.subtype ∘ₗ b.equivFun.symm.toLinearMap with hF
  have hker : LinearMap.ker F = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    exact Subtype.val_injective.comp b.equivFun.symm.injective
  obtain ⟨G, hG⟩ := F.exists_leftInverse_of_injective hker
  set C : Fin k → Fin d → ℂ := fun i x => G (Pi.single x 1) i with hCdef
  have hFj : ∀ j, F (Pi.single j 1) = bv j := by
    intro j
    simp only [hF, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
      Module.Basis.equivFun_symm_apply, Submodule.coe_subtype, hbv]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [Pi.single_apply, hij]
    · intro h; exact absurd (mem_univ j) h
  have hC : ∀ i j, ∑ x, C i x * bv j x = if i = j then 1 else 0 := by
    intro i j
    have h1 : ∑ x, C i x * bv j x = G (bv j) i := by
      have : bv j = ∑ x, bv j x • (Pi.single x (1 : ℂ) : Fin d → ℂ) := by
        funext z; simp [Pi.single_apply, Finset.sum_apply]
      conv_rhs => rw [this]
      rw [map_sum, Finset.sum_apply]
      apply Finset.sum_congr rfl
      intro x _
      rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [h1, ← hFj j]
    have := congrArg (fun f => f (Pi.single j (1 : ℂ))) hG
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq] at this
    rw [this, Pi.single_apply]
  set Φ : (Fin m → Fin k) → ((Fin m → Fin d) → ℂ) → ℂ :=
    fun τ f => ∑ y, (∏ l, C (τ l) (y l)) * f y with hΦ
  have hΦB : ∀ τ σ, Φ τ (Bt σ) = if τ = σ then 1 else 0 := by
    intro τ σ
    simp only [hΦ, hBt]
    have : ∀ y : Fin m → Fin d, (∏ l, C (τ l) (y l)) * ∏ l, bv (σ l) (y l) =
        ∏ l, (C (τ l) (y l) * bv (σ l) (y l)) := fun y => (Finset.prod_mul_distrib).symm
    simp only [this]
    rw [← Fintype.prod_sum (fun l x => C (τ l) x * bv (σ l) x)]
    simp only [hC]
    rw [Fintype.prod_boole]
    by_cases h : τ = σ
    · subst h; simp
    · rw [if_neg (fun h' => h (funext h')), if_neg h]
  have hΦS : ∀ τ α, Φ τ (Sa α) = if msOf τ = α then 1 else 0 := by
    intro τ α
    have : Φ τ (Sa α) = ∑ σ ∈ univ.filter (fun σ => msOf σ = α), Φ τ (Bt σ) := by
      simp only [hΦ, hSa, Finset.sum_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
    rw [this]
    simp only [hΦB]
    rw [Finset.sum_ite_eq]
    simp
  have hli : LinearIndependent ℂ Sa := by
    rw [linearIndependent_iff']
    intro s g hsg β hβ
    obtain ⟨τ, hτ⟩ := msOf_surj β
    have h1 := congrArg (Φ τ) hsg
    have h2 : Φ τ (∑ α ∈ s, g α • Sa α) = ∑ α ∈ s, g α * Φ τ (Sa α) := by
      simp only [hΦ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro α _
      apply Finset.sum_congr rfl
      intro y _
      ring
    rw [h2] at h1
    simp only [hΦS, hτ] at h1
    have h0 : Φ τ 0 = 0 := by simp [hΦ]
    rw [h0] at h1
    rw [Finset.sum_eq_single β] at h1
    · simpa using h1
    · intro α _ hαβ; rw [if_neg (Ne.symm hαβ), mul_zero]
    · intro h; exact absurd hβ h
  rw [hT, finrank_span_eq_card hli, Sym.card_sym_eq_choose, Fintype.card_fin]

end CT72

namespace CT72

open Finset

variable {n m d : ℕ}

def wvec (n m : ℕ) (hd : 0 < d) (ψ : Fin d → ℂ) : (Fin n → Fin d) → ℂ := fun x =>
  ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = m),
    ∏ j, if j ∈ S then ψ (x j) else if x j = ⟨0, hd⟩ then (1 : ℂ) else 0

def emb (n : ℕ) (hd : 0 < d) (y : Fin m → Fin d) : Fin n → Fin d :=
  fun j => if h : (j : ℕ) < m then y ⟨j, h⟩ else ⟨0, hd⟩

def Lmap (n m : ℕ) (hd : 0 < d) : ((Fin n → Fin d) → ℂ) →ₗ[ℂ] ((Fin m → Fin d) → ℂ) where
  toFun F := fun y => F (emb n hd y)
  map_add' F G := rfl
  map_smul' c F := rfl

noncomputable def Rmap (n m : ℕ) (hd : 0 < d) : ((Fin m → Fin d) → ℂ) →ₗ[ℂ] ((Fin n → Fin d) → ℂ) where
  toFun F := fun x => ∑ S : Finset (Fin n), if h : S.card = m then
      (∏ j, if j ∈ S then (1 : ℂ) else if x j = ⟨0, hd⟩ then 1 else 0) *
        F (fun l => x (S.orderEmbOfFin h l)) else 0
  map_add' F G := by
    funext x
    simp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro S _
    split_ifs <;> ring
  map_smul' c F := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S _
    split_ifs <;> ring

lemma L_wv (hd : 0 < d) (hmn : m ≤ n) (ψ : Fin d → ℂ) (hψ : ψ ⟨0, hd⟩ = 0) :
    Lmap n m hd (wvec n m hd ψ) = tpow m ψ := by
  funext y
  simp only [Lmap, LinearMap.coe_mk, AddHom.coe_mk, wvec, tpow]
  set S0 : Finset (Fin n) := univ.map (Fin.castLEEmb hmn) with hS0
  have hS0c : S0.card = m := by rw [hS0, card_map, card_univ, Fintype.card_fin]
  have hmem : ∀ j : Fin n, j ∈ S0 ↔ (j : ℕ) < m := by
    intro j
    rw [hS0, mem_map]
    constructor
    · rintro ⟨a, _, rfl⟩; simp
    · intro h; exact ⟨⟨j, h⟩, mem_univ _, by ext; simp⟩
  rw [Finset.sum_eq_single S0]
  · have e1 : ∀ j : Fin n, (if j ∈ S0 then ψ (emb n hd y j) else
        if emb n hd y j = ⟨0, hd⟩ then (1 : ℂ) else 0) =
        if j ∈ S0 then ψ (emb n hd y j) else 1 := by
      intro j
      by_cases hj : j ∈ S0
      · rw [if_pos hj, if_pos hj]
      · rw [if_neg hj, if_neg hj]
        have : emb n hd y j = ⟨0, hd⟩ := by
          simp only [emb]; rw [dif_neg (by rw [hmem] at hj; exact hj)]
        rw [if_pos this]
    simp only [e1]
    rw [Fintype.prod_ite_mem, hS0, prod_map]
    apply Finset.prod_congr rfl
    intro l _
    simp only [emb, Fin.castLEEmb_apply, Fin.coe_castLE]
    rw [dif_pos l.isLt]
  · intro S hS hne
    rw [mem_filter] at hS
    obtain ⟨j, hjS, hj0⟩ : ∃ j ∈ S, j ∉ S0 := by
      by_contra hcon
      push Not at hcon
      exact hne (Finset.eq_of_subset_of_card_le (fun j hj => hcon j hj) (by rw [hS.2, hS0c]))
    apply Finset.prod_eq_zero (mem_univ j)
    rw [if_pos hjS]
    have : emb n hd y j = ⟨0, hd⟩ := by
      simp only [emb]; rw [dif_neg (by rw [hmem] at hj0; exact hj0)]
    rw [this, hψ]
  · intro h
    exact absurd (mem_filter.mpr ⟨mem_univ S0, hS0c⟩ :
      S0 ∈ (univ : Finset (Finset (Fin n))).filter (fun S => S.card = m)) h

lemma R_tpow (hd : 0 < d) (ψ : Fin d → ℂ) :
    Rmap n m hd (tpow m ψ) = wvec n m hd ψ := by
  funext x
  simp only [Rmap, LinearMap.coe_mk, AddHom.coe_mk, wvec, tpow]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro S _
  by_cases h : S.card = m
  · rw [dif_pos h, if_pos h]
    have e1 : ∀ j : Fin n, (if j ∈ S then ψ (x j) else if x j = ⟨0, hd⟩ then (1 : ℂ) else 0) =
        (if j ∈ S then (1 : ℂ) else if x j = ⟨0, hd⟩ then 1 else 0) * (if j ∈ S then ψ (x j) else 1) := by
      intro j; split_ifs <;> simp
    rw [Finset.prod_congr rfl (fun j _ => e1 j), Finset.prod_mul_distrib, Fintype.prod_ite_mem]
    congr 1
    conv_rhs => rw [← Finset.image_orderEmbOfFin_univ S h]
    rw [Finset.prod_image (fun a _ b _ hab => (S.orderEmbOfFin h).injective hab)]
  · rw [dif_neg h, if_neg h]

theorem main (n m d : ℕ) (hm : 0 < m) (hmn : m ≤ n) (hd : 0 < d) (Pi0 : Submodule ℂ (Fin d → ℂ))
    (hPi : ∀ ψ ∈ Pi0, ψ ⟨0, hd⟩ = 0) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range fun ψ : Pi0 => wvec n m hd (ψ : Fin d → ℂ))) =
      Nat.choose (Module.finrank ℂ Pi0 + m - 1) m := by
  set W := Submodule.span ℂ (Set.range fun ψ : Pi0 => wvec n m hd (ψ : Fin d → ℂ)) with hW
  set T := Submodule.span ℂ (Set.range fun ψ : Pi0 => tpow m (ψ : Fin d → ℂ)) with hT
  have h1 : W.map (Lmap n m hd) = T := by
    rw [hW, Submodule.map_span, ← Set.range_comp]
    congr 2
    funext ψ
    exact L_wv hd hmn _ (hPi _ ψ.2)
  have h2 : T.map (Rmap n m hd) = W := by
    rw [hT, Submodule.map_span, ← Set.range_comp]
    congr 2
    funext ψ
    exact R_tpow hd _
  have le1 : Module.finrank ℂ T ≤ Module.finrank ℂ W := by
    rw [← h1]; exact Submodule.finrank_map_le _ _
  have le2 : Module.finrank ℂ W ≤ Module.finrank ℂ T := by
    rw [← h2]; exact Submodule.finrank_map_le _ _
  rw [le_antisymm le2 le1, hT, finrank_tpow Pi0 hm]

end CT72
theorem solution (n m d : ℕ) (hm : 0 < m) (hmn : m ≤ n) (hd : 0 < d) (Pi0 : Submodule ℂ (Fin d → ℂ))
    (hPi : ∀ ψ ∈ Pi0, ψ ⟨0, hd⟩ = 0) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range fun ψ : Pi0 => fun x : Fin n → Fin d =>
        ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = m),
          ∏ j, if j ∈ S then (ψ : Fin d → ℂ) (x j) else if x j = ⟨0, hd⟩ then (1 : ℂ) else 0)) =
      Nat.choose (Module.finrank ℂ Pi0 + m - 1) m :=
  CT72.main n m d hm hmn hd Pi0 hPi
