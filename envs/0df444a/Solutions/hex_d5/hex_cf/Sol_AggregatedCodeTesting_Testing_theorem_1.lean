-- Prove2me | solution 1 for AggregatedCodeTesting.Testing.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T14:40:21.502259+00:00
-- url     : https://prove2.me/submissions/ecf8e5ff-1f3e-421c-bc5a-400cd8f28183

import Mathlib
import Definitions.hex_8d.hex_41.Def_AggregatedCodeTesting_Testing_Model

open Finset Classical

open AggregatedCodeTesting.Testing

namespace P2M_d5cfb696

open MvPolynomial

variable {m : ℕ}

lemma proj_apply (D : Finset (Fin m)) (x : Word m) (e : Fin m) :
    proj D x e = if e ∈ D then x e else 0 := rfl

lemma proj_add (D : Finset (Fin m)) (x y : Word m) : proj D (x + y) = proj D x + proj D y := by
  funext e; simp only [proj, Pi.add_apply]; split_ifs <;> simp

lemma proj_sub (D : Finset (Fin m)) (x y : Word m) : proj D (x - y) = proj D x - proj D y := by
  funext e; simp only [proj, Pi.sub_apply]; split_ifs <;> simp

lemma proj_neg (D : Finset (Fin m)) (x : Word m) : proj D (-x) = -proj D x := by
  funext e; simp only [proj, Pi.neg_apply]; split_ifs <;> simp

lemma proj_zero (D : Finset (Fin m)) : proj D (0 : Word m) = 0 := by
  funext e; simp [proj]

lemma proj_proj (D D' : Finset (Fin m)) (x : Word m) : proj D (proj D' x) = proj (D ∩ D') x := by
  funext e; simp only [proj, Finset.mem_inter]; split_ifs <;> tauto

lemma proj_univ (x : Word m) : proj univ x = x := by
  funext e; simp [proj]

lemma proj_idem (D : Finset (Fin m)) (x : Word m) : proj D (proj D x) = proj D x := by
  rw [proj_proj, Finset.inter_self]

section Compat
variable (C : Submodule (ZMod 2) (Word m))

lemma compat_univ : IsCompatible C univ := fun c hc => by rw [proj_univ]; exact hc

lemma compat_inter {D D' : Finset (Fin m)} (h : IsCompatible C D) (h' : IsCompatible C D') :
    IsCompatible C (D ∩ D') := fun c hc => by rw [← proj_proj]; exact h _ (h' _ hc)

lemma compat_compl {D : Finset (Fin m)} (h : IsCompatible C D) : IsCompatible C Dᶜ := by
  intro c hc
  have : proj Dᶜ c = c - proj D c := by
    funext e; simp only [proj, Finset.mem_compl, Pi.sub_apply]; split_ifs <;> simp_all
  rw [this]; exact C.sub_mem hc (h c hc)

lemma mem_blockOf_self (e : Fin m) : e ∈ blockOf C e := by
  simp only [blockOf, Finset.mem_filter, Finset.mem_univ, true_and]
  intro D _ he; exact he

lemma blockOf_subset {D : Finset (Fin m)} {e : Fin m} (hD : IsCompatible C D) (he : e ∈ D) :
    blockOf C e ⊆ D := by
  intro f hf
  simp only [blockOf, Finset.mem_filter, Finset.mem_univ, true_and] at hf
  exact hf D hD he

lemma compat_filter_all (S : Finset (Finset (Fin m))) (hS : ∀ D ∈ S, IsCompatible C D) :
    IsCompatible C (univ.filter fun f => ∀ D ∈ S, f ∈ D) := by
  induction S using Finset.induction_on with
  | empty => simpa using compat_univ C
  | insert D S hDS ih =>
    have h1 : (univ.filter fun f => ∀ D' ∈ insert D S, f ∈ D') =
        D ∩ (univ.filter fun f => ∀ D' ∈ S, f ∈ D') := by
      ext f; simp
    rw [h1]
    exact compat_inter C (hS D (Finset.mem_insert_self _ _))
      (ih fun D' hD' => hS D' (Finset.mem_insert_of_mem hD'))

lemma compat_blockOf (e : Fin m) : IsCompatible C (blockOf C e) := by
  have h : blockOf C e = univ.filter fun f =>
      ∀ D ∈ (univ.filter fun D : Finset (Fin m) => IsCompatible C D ∧ e ∈ D), f ∈ D := by
    ext f; simp [blockOf]
  rw [h]
  apply compat_filter_all
  intro D hD; simp at hD; exact hD.1

lemma blockOf_eq_of_mem {e f : Fin m} (h : f ∈ blockOf C e) : blockOf C f = blockOf C e := by
  have h1 : blockOf C f ⊆ blockOf C e := blockOf_subset C (compat_blockOf C e) h
  have h2 : e ∈ blockOf C f := by
    by_contra hne
    have hc : IsCompatible C (blockOf C e ∩ (blockOf C f)ᶜ) :=
      compat_inter C (compat_blockOf C e) (compat_compl C (compat_blockOf C f))
    have := blockOf_subset C hc (Finset.mem_inter.2 ⟨mem_blockOf_self C e, by simpa using hne⟩) h
    simp only [Finset.mem_inter, Finset.mem_compl] at this
    exact this.2 (mem_blockOf_self C f)
  exact Finset.Subset.antisymm h1 (blockOf_subset C (compat_blockOf C f) h2)

end Compat

section Blocks
variable (C : Submodule (ZMod 2) (Word m))

lemma mem_blocks_iff (D : Finset (Fin m)) : D ∈ blocks C ↔ ∃ f, blockOf C f = D := by
  simp [blocks]

lemma blockOf_mem_blocks (e : Fin m) : blockOf C e ∈ blocks C := (mem_blocks_iff C _).2 ⟨e, rfl⟩

lemma sum_proj_blocks_apply (v : Finset (Fin m) → Word m) (e : Fin m) :
    (∑ D ∈ blocks C, proj D (v D)) e = v (blockOf C e) e := by
  rw [Finset.sum_apply, Finset.sum_eq_single_of_mem (blockOf C e) (blockOf_mem_blocks C e)]
  · simp [proj_apply, mem_blockOf_self]
  · intro D hD hne
    obtain ⟨f, rfl⟩ := (mem_blocks_iff C D).1 hD
    rw [proj_apply]
    split_ifs with he
    · exact absurd (blockOf_eq_of_mem C he).symm hne
    · rfl

end Blocks

section ProfileToLaw
variable (C : Submodule (ZMod 2) (Word m))

lemma exists_perm {w : ℕ} (D : Finset (Fin m)) (ℓ ℓ' : Fin w → Word m)
    (h : ∀ x, cosetCount C D ℓ x = cosetCount C D ℓ' x) :
    ∃ π : Fin w ≃ Fin w, ∀ j, proj D (ℓ j - ℓ' (π j)) ∈ C := by
  let s : Setoid (Word m) :=
    { r := fun x y => proj D (x - y) ∈ C
      iseqv := ⟨fun x => by simp [proj_zero],
        fun {x y} hxy => by
          have : proj D (y - x) = -proj D (x - y) := by rw [← proj_neg, neg_sub]
          rw [this]; exact C.neg_mem hxy,
        fun {x y z} hxy hyz => by
          have : proj D (x - z) = proj D (x - y) + proj D (y - z) := by
            rw [← proj_add]; congr 1; abel
          rw [this]; exact C.add_mem hxy hyz⟩ }
  let f : Fin w → Quotient s := fun j => Quotient.mk s (ℓ j)
  let g : Fin w → Quotient s := fun j => Quotient.mk s (ℓ' j)
  have hcard : ∀ q, Fintype.card {j // f j = q} = Fintype.card {j // g j = q} := by
    intro q
    induction q using Quotient.inductionOn with
    | h x =>
      have hx := h x
      simp only [cosetCount] at hx
      rw [Fintype.card_subtype, Fintype.card_subtype]
      have e1 : (univ.filter fun j => f j = Quotient.mk s x) =
          (univ.filter fun j => proj D (ℓ j - x) ∈ C) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
        exact Quotient.eq (r := s)
      have e2 : (univ.filter fun j => g j = Quotient.mk s x) =
          (univ.filter fun j => proj D (ℓ' j - x) ∈ C) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, g]
        exact Quotient.eq (r := s)
      rw [e1, e2]; exact hx
  let e : ∀ q, {j // f j = q} ≃ {j // g j = q} := fun q => Fintype.equivOfCardEq (hcard q)
  refine ⟨Equiv.ofFiberEquiv e, fun j => ?_⟩
  have h1 := Equiv.ofFiberEquiv_map e j
  have h2 : proj D (ℓ' (Equiv.ofFiberEquiv e j) - ℓ j) ∈ C := Quotient.exact h1
  have : proj D (ℓ j - ℓ' (Equiv.ofFiberEquiv e j)) =
      -proj D (ℓ' (Equiv.ofFiberEquiv e j) - ℓ j) := by rw [← proj_neg, neg_sub]
  rw [this]; exact C.neg_mem h2

lemma card_filter_le {w : ℕ} (ℓ ℓ' : Fin w → Word m)
    (hcnt : ∀ D ∈ blocks C, ∀ x, cosetCount C D ℓ x = cosetCount C D ℓ' x)
    (hh : Fin m → Fin (w + 1)) :
    (univ.filter fun U : Fin w → ↥C => aggregate (fun j => ℓ j + (U j : Word m)) = hh).card ≤
    (univ.filter fun U : Fin w → ↥C => aggregate (fun j => ℓ' j + (U j : Word m)) = hh).card := by
  have hex : ∀ D, ∃ π : Fin w ≃ Fin w, D ∈ blocks C → ∀ j, proj D (ℓ j - ℓ' (π j)) ∈ C := by
    intro D
    by_cases hD : D ∈ blocks C
    · obtain ⟨π, hπ⟩ := exists_perm C D ℓ ℓ' (hcnt D hD)
      exact ⟨π, fun _ => hπ⟩
    · exact ⟨Equiv.refl _, fun h => absurd h hD⟩
  choose π hπ using hex
  have hmem : ∀ (U : Fin w → ↥C) (k : Fin w),
      (∑ D ∈ blocks C, proj D (ℓ ((π D).symm k) + (U ((π D).symm k) : Word m) - ℓ' k)) ∈ C := by
    intro U k
    refine Submodule.sum_mem _ fun D hD => ?_
    have e1 : proj D (ℓ ((π D).symm k) + (U ((π D).symm k) : Word m) - ℓ' k) =
        proj D (ℓ ((π D).symm k) - ℓ' (π D ((π D).symm k))) + proj D (U ((π D).symm k) : Word m) := by
      rw [← proj_add, Equiv.apply_symm_apply]; congr 1; abel
    rw [e1]
    refine C.add_mem (hπ D hD _) ?_
    obtain ⟨f, rfl⟩ := (mem_blocks_iff C D).1 hD
    exact compat_blockOf C f _ (U _).2
  let Φ : (Fin w → ↥C) → (Fin w → ↥C) := fun U k =>
    ⟨∑ D ∈ blocks C, proj D (ℓ ((π D).symm k) + (U ((π D).symm k) : Word m) - ℓ' k), hmem U k⟩
  have hΦ : ∀ U k e, ((Φ U k : Word m)) e =
      ℓ ((π (blockOf C e)).symm k) e + (U ((π (blockOf C e)).symm k) : Word m) e - ℓ' k e := by
    intro U k e
    simp only [Φ]
    rw [sum_proj_blocks_apply C (fun D => ℓ ((π D).symm k) + (U ((π D).symm k) : Word m) - ℓ' k) e]
    simp
  apply Finset.card_le_card_of_injOn Φ
  · intro U hU
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hU ⊢
    rw [← hU]
    funext e
    apply Fin.ext
    simp only [aggregate]
    have : ∀ k, ((ℓ' k + (Φ U k : Word m)) e).val =
        ((ℓ ((π (blockOf C e)).symm k) + (U ((π (blockOf C e)).symm k) : Word m)) e).val := by
      intro k
      rw [Pi.add_apply, hΦ, Pi.add_apply]
      congr 1; ring
    simp_rw [this]
    exact Equiv.sum_comp (π (blockOf C e)).symm
      (fun j => ((ℓ j + (U j : Word m)) e).val)
  · intro U _ V _ hUV
    funext j
    apply Subtype.ext
    funext e
    have h1 := congrArg (fun W => ((W (π (blockOf C e) j) : Word m)) e) hUV
    simp only [hΦ, Equiv.symm_apply_apply] at h1
    have := congrArg (· + ℓ' (π (blockOf C e) j) e - ℓ j e) h1
    simpa using this

lemma law_eq_of_profile {w : ℕ} (ℓ ℓ' : Fin w → Word m) (h : profile C ℓ = profile C ℓ') :
    law C ℓ = law C ℓ' := by
  have hcnt : ∀ D ∈ blocks C, ∀ x, cosetCount C D ℓ x = cosetCount C D ℓ' x := by
    intro D hD x
    have := congrFun (congrFun h ⟨D, hD⟩) x
    simpa [profile] using this
  funext hh
  unfold law
  congr 2
  exact_mod_cast le_antisymm (card_filter_le C ℓ ℓ' hcnt hh)
    (card_filter_le C ℓ' ℓ (fun D hD x => (hcnt D hD x).symm) hh)

end ProfileToLaw

section Poly

/-- monomial attached to a binary word -/
noncomputable def mono (y : Word m) : MvPolynomial (Fin m) ℚ := ∏ e, X e ^ (y e).val

noncomputable def expo (y : Word m) : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm fun e => (y e).val

lemma expo_apply (y : Word m) (e : Fin m) : expo y e = (y e).val := rfl

lemma mono_eq (y : Word m) : mono y = monomial (expo y) 1 := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  simp [mono, expo_apply]

lemma expo_inj {y y' : Word m} (h : expo y = expo y') : y = y' := by
  funext e
  have := congrArg (· e) h
  simp only [expo_apply] at this
  exact ZMod.val_injective _ this

variable (C : Submodule (ZMod 2) (Word m))

noncomputable def Qp (D : Finset (Fin m)) (x : Word m) : MvPolynomial (Fin m) ℚ :=
  ∑ c : ↥C, mono (proj D (x + c))

lemma coeff_Qp (D : Finset (Fin m)) (x : Word m) (s : Fin m →₀ ℕ) :
    coeff s (Qp C D x) = ∑ c : ↥C, if expo (proj D (x + c)) = s then (1 : ℚ) else 0 := by
  simp only [Qp, coeff_sum, mono_eq, coeff_monomial]

lemma coeff_Qp_ne_zero {D : Finset (Fin m)} {x : Word m} {s : Fin m →₀ ℕ}
    (h : ∃ c : ↥C, expo (proj D (x + c)) = s) : coeff s (Qp C D x) ≠ 0 := by
  obtain ⟨c, hc⟩ := h
  rw [coeff_Qp]
  apply ne_of_gt
  calc (0 : ℚ) < 1 := one_pos
    _ = (if expo (proj D (x + c)) = s then (1 : ℚ) else 0) := by rw [if_pos hc]
    _ ≤ _ := Finset.single_le_sum (f := fun c : ↥C => if expo (proj D (x + c)) = s then (1 : ℚ) else 0)
        (fun c _ => by split_ifs <;> norm_num) (Finset.mem_univ c)

lemma exists_of_coeff_Qp_ne_zero {D : Finset (Fin m)} {x : Word m} {s : Fin m →₀ ℕ}
    (h : coeff s (Qp C D x) ≠ 0) : ∃ c : ↥C, expo (proj D (x + c)) = s := by
  rw [coeff_Qp] at h
  obtain ⟨c, _, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨c, ?_⟩
  by_contra hne
  exact hc (if_neg hne)

lemma Qp_ne_zero (D : Finset (Fin m)) (x : Word m) : Qp C D x ≠ 0 := by
  intro h
  have := coeff_Qp_ne_zero C (D := D) (x := x) ⟨0, rfl⟩
  rw [h, coeff_zero] at this
  exact this rfl

lemma Qp_congr (D : Finset (Fin m)) {x x' : Word m} (h : proj D (x - x') ∈ C) :
    Qp C D x = Qp C D x' := by
  unfold Qp
  let d : ↥C := ⟨proj D (x - x'), h⟩
  conv_rhs => rw [← Equiv.sum_comp (Equiv.addRight d)]
  refine Finset.sum_congr rfl fun c _ => ?_
  congr 1
  simp only [Equiv.coe_addRight, Submodule.coe_add, d]
  simp only [proj_add, proj_idem, proj_sub]
  abel

lemma proj_mem_of_associated {D : Finset (Fin m)} (hD : IsCompatible C D) {x x' : Word m}
    (h : Associated (Qp C D x) (Qp C D x')) : proj D (x - x') ∈ C := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨r, _, hr⟩ := (isUnit_iff_eq_C_of_isReduced (P := (u : MvPolynomial (Fin m) ℚ))).1 u.isUnit
  have h1 : coeff (expo (proj D x')) (Qp C D x') ≠ 0 :=
    coeff_Qp_ne_zero C ⟨0, by simp⟩
  rw [← hu, hr, mul_comm, coeff_C_mul] at h1
  have h2 : coeff (expo (proj D x')) (Qp C D x) ≠ 0 := right_ne_zero_of_mul h1
  obtain ⟨c, hc⟩ := exists_of_coeff_Qp_ne_zero C h2
  have hc' := expo_inj hc
  have : proj D (x - x') = -proj D (c : Word m) := by
    rw [proj_sub, ← hc', proj_add]; abel
  rw [this]
  exact C.neg_mem (hD _ c.2)

end Poly

section LawToProfile
variable (C : Submodule (ZMod 2) (Word m))

noncomputable def monoH {w : ℕ} (h : Fin m → Fin (w + 1)) : MvPolynomial (Fin m) ℚ :=
  ∏ e, X e ^ (h e : ℕ)

lemma prod_mono_eq {w : ℕ} (Y : Fin w → Word m) : ∏ j, mono (Y j) = monoH (aggregate Y) := by
  simp only [mono, monoH, aggregate]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [Finset.prod_pow_eq_pow_sum]

noncomputable def Gf {w : ℕ} (ℓ : Fin w → Word m) : MvPolynomial (Fin m) ℚ :=
  ∑ U : Fin w → ↥C, ∏ j, mono (ℓ j + (U j : Word m))

lemma Gf_eq {w : ℕ} (ℓ : Fin w → Word m) :
    Gf C ℓ = ∑ h : Fin m → Fin (w + 1),
      ((univ.filter fun U : Fin w → ↥C => aggregate (fun j => ℓ j + (U j : Word m)) = h).card : ℚ)
        • monoH h := by
  simp only [Gf, prod_mono_eq]
  rw [← Finset.sum_fiberwise univ (fun U : Fin w → ↥C => aggregate (fun j => ℓ j + (U j : Word m)))]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => monoH h) (fun U hU => by
    simp only [Finset.mem_filter] at hU; rw [hU.2])]
  rw [Finset.sum_const, Nat.cast_smul_eq_nsmul]

lemma Gf_eq_of_law {w : ℕ} {ℓ ℓ' : Fin w → Word m} (h : law C ℓ = law C ℓ') :
    Gf C ℓ = Gf C ℓ' := by
  rw [Gf_eq, Gf_eq]
  refine Finset.sum_congr rfl fun hh _ => ?_
  have h1 := congrFun h hh
  unfold law at h1
  have hpos : (0 : ℝ) < (Fintype.card ↥C : ℝ) ^ w := by
    apply pow_pos; exact_mod_cast Fintype.card_pos
  rw [div_left_inj' hpos.ne'] at h1
  have h2 := Nat.cast_injective h1
  rw [h2]

noncomputable def evD (D : Finset (Fin m)) : MvPolynomial (Fin m) ℚ →ₐ[ℚ] MvPolynomial (Fin m) ℚ :=
  aeval fun e => if e ∈ D then X e else 1

lemma evD_mono (D : Finset (Fin m)) (y : Word m) : evD D (mono y) = mono (proj D y) := by
  simp only [evD, mono, map_prod, map_pow, aeval_X, proj]
  refine Finset.prod_congr rfl fun e _ => ?_
  split_ifs <;> simp

lemma evD_Gf {w : ℕ} (D : Finset (Fin m)) (ℓ : Fin w → Word m) :
    evD D (Gf C ℓ) = ∏ j, Qp C D (ℓ j) := by
  simp only [Gf, Qp, map_sum, map_prod, evD_mono]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

lemma prod_Qp_eq_of_law {w : ℕ} {ℓ ℓ' : Fin w → Word m} (h : law C ℓ = law C ℓ')
    (D : Finset (Fin m)) : ∏ j, Qp C D (ℓ j) = ∏ j, Qp C D (ℓ' j) := by
  rw [← evD_Gf, ← evD_Gf, Gf_eq_of_law C h]

lemma Qp_support_le_one (D : Finset (Fin m)) (x : Word m) {s : Fin m →₀ ℕ}
    (hs : s ∈ (Qp C D x).support) (e : Fin m) : s e ≤ 1 := by
  obtain ⟨c, rfl⟩ := exists_of_coeff_Qp_ne_zero C (mem_support_iff.1 hs)
  rw [expo_apply]
  have := ZMod.val_lt (proj D (x + (c : Word m)) e)
  omega

lemma Qp_support_out (D : Finset (Fin m)) (x : Word m) {s : Fin m →₀ ℕ}
    (hs : s ∈ (Qp C D x).support) {e : Fin m} (he : e ∉ D) : s e = 0 := by
  obtain ⟨c, rfl⟩ := exists_of_coeff_Qp_ne_zero C (mem_support_iff.1 hs)
  rw [expo_apply, proj_apply, if_neg he]
  rfl

lemma isUnit_of_degreeOf_zero {p : MvPolynomial (Fin m) ℚ} (hp : p ≠ 0)
    (h : ∀ e, degreeOf e p = 0) : IsUnit p := by
  have hs : ∀ s ∈ p.support, s = 0 := by
    intro s hs
    ext e
    have := monomial_le_degreeOf e hs
    rw [h e] at this
    simp only [Finsupp.coe_zero, Pi.zero_apply]
    omega
  have hc : coeff 0 p ≠ 0 := by
    intro h0
    apply hp
    ext s
    rw [coeff_zero]
    by_contra hne
    have hs' : s ∈ p.support := mem_support_iff.2 hne
    rw [hs s hs'] at hne
    exact hne h0
  rw [isUnit_iff_totalDegree_of_isReduced]
  refine ⟨isUnit_iff_ne_zero.2 hc, ?_⟩
  apply le_antisymm _ (Nat.zero_le _)
  apply Finset.sup_le
  intro s hs'
  rw [hs s hs']
  simp

lemma Qp_unit_or_irreducible (e₀ : Fin m) (x : Word m) :
    IsUnit (Qp C (blockOf C e₀) x) ∨ Irreducible (Qp C (blockOf C e₀) x) := by
  set D := blockOf C e₀ with hD
  have hDc : IsCompatible C D := compat_blockOf C e₀
  by_cases hu : IsUnit (Qp C D x)
  · left; exact hu
  right
  refine ⟨hu, fun g h hgh => ?_⟩
  have hP0 : Qp C D x ≠ 0 := Qp_ne_zero C D x
  have hg0 : g ≠ 0 := by rintro rfl; rw [zero_mul] at hgh; exact hP0 hgh
  have hh0 : h ≠ 0 := by rintro rfl; rw [mul_zero] at hgh; exact hP0 hgh
  have hdeg : ∀ e, degreeOf e g + degreeOf e h ≤ 1 := by
    intro e
    rw [← degreeOf_mul_eq hg0 hh0, ← hgh, degreeOf_le_iff]
    intro s hs
    exact Qp_support_le_one C D x hs e
  have hdegD : ∀ e, e ∉ D → degreeOf e g = 0 ∧ degreeOf e h = 0 := by
    intro e he
    have h1 : degreeOf e (Qp C D x) = 0 := by
      apply Nat.eq_zero_of_le_zero
      rw [degreeOf_le_iff]
      intro s hs
      rw [Qp_support_out C D x hs he]
    rw [hgh, degreeOf_mul_eq hg0 hh0] at h1
    omega
  have hsg : ∀ a ∈ g.support, ∀ e, degreeOf e g = 0 → a e = 0 := fun a ha e he => by
    have := monomial_le_degreeOf e ha; omega
  have hsh : ∀ b ∈ h.support, ∀ e, degreeOf e h = 0 → b e = 0 := fun b hb e he => by
    have := monomial_le_degreeOf e hb; omega
  have hS2 : ∀ s, coeff s (Qp C D x) ≠ 0 → ∃ a ∈ g.support, ∃ b ∈ h.support, s = a + b := by
    intro s hs
    rw [hgh, coeff_mul] at hs
    obtain ⟨⟨a, b⟩, hab, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    exact ⟨a, mem_support_iff.2 (left_ne_zero_of_mul hne), b,
      mem_support_iff.2 (right_ne_zero_of_mul hne), hab.symm⟩
  have hS3 : ∀ a ∈ g.support, ∀ b ∈ h.support, coeff (a + b) (Qp C D x) ≠ 0 := by
    intro a ha b hb
    rw [hgh, coeff_mul, Finset.sum_eq_single (a, b)]
    · exact mul_ne_zero (mem_support_iff.1 ha) (mem_support_iff.1 hb)
    · rintro ⟨a', b'⟩ hab' hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab'
      by_contra hc
      have ha' : a' ∈ g.support := mem_support_iff.2 (left_ne_zero_of_mul hc)
      have hb' : b' ∈ h.support := mem_support_iff.2 (right_ne_zero_of_mul hc)
      apply hne
      have key : ∀ e, a' e = a e ∧ b' e = b e := by
        intro e
        have hsum := congrArg (· e) hab'
        simp only [Finsupp.add_apply] at hsum
        by_cases hge : degreeOf e g = 0
        · have h1 := hsg a' ha' e hge
          have h2 := hsg a ha e hge
          omega
        · have hhe : degreeOf e h = 0 := by have := hdeg e; omega
          have h1 := hsh b' hb' e hhe
          have h2 := hsh b hb e hhe
          omega
      exact Prod.ext (Finsupp.ext fun e => (key e).1) (Finsupp.ext fun e => (key e).2)
    · intro habs
      exfalso
      apply habs
      simp only [Finset.HasAntidiagonal.mem_antidiagonal]
  -- the coordinates of `D` carried by `g` form a compatible set
  let D₁ := D.filter fun e => 0 < degreeOf e g
  have hD₁ : IsCompatible C D₁ := by
    intro c hc
    have h0 : coeff (expo (proj D (x + ((0 : ↥C) : Word m)))) (Qp C D x) ≠ 0 :=
      coeff_Qp_ne_zero C ⟨0, rfl⟩
    have h1 : coeff (expo (proj D (x + ((⟨c, hc⟩ : ↥C) : Word m)))) (Qp C D x) ≠ 0 :=
      coeff_Qp_ne_zero C ⟨⟨c, hc⟩, rfl⟩
    obtain ⟨a₀, ha₀, b₀, hb₀, he0⟩ := hS2 _ h0
    obtain ⟨a₁, ha₁, b₁, hb₁, he1⟩ := hS2 _ h1
    obtain ⟨c', hc'⟩ := exists_of_coeff_Qp_ne_zero C (hS3 a₁ ha₁ b₀ hb₀)
    have hclaim : proj D₁ c = proj D (c' : Word m) := by
      funext e
      have hy2 := congrArg (· e) hc'
      have hy0 := congrArg (· e) he0
      have hy1 := congrArg (· e) he1
      simp only [expo_apply, Finsupp.add_apply] at hy2 hy0 hy1
      by_cases heD : e ∈ D
      · simp only [proj_apply, heD, if_true, Pi.add_apply, ZeroMemClass.coe_zero,
          add_zero] at hy0 hy1 hy2 ⊢
        by_cases hge : 0 < degreeOf e g
        · have hhe : degreeOf e h = 0 := by have := hdeg e; omega
          have hb0 := hsh b₀ hb₀ e hhe
          have hb1 := hsh b₁ hb₁ e hhe
          have h3 : x e + (c' : Word m) e = x e + c e := ZMod.val_injective _ (by omega)
          have h4 : e ∈ D₁ := Finset.mem_filter.2 ⟨heD, hge⟩
          rw [if_pos h4]
          exact (add_left_cancel h3).symm
        · have hge' : degreeOf e g = 0 := by omega
          have ha0 := hsg a₀ ha₀ e hge'
          have ha1 := hsg a₁ ha₁ e hge'
          have h3 : x e + (c' : Word m) e = x e + 0 := ZMod.val_injective _ (by simp; omega)
          have h4 : e ∉ D₁ := fun h4 => hge (Finset.mem_filter.1 h4).2
          rw [if_neg h4]
          exact (add_left_cancel h3).symm
      · have h4 : e ∉ D₁ := fun h4 => heD (Finset.mem_filter.1 h4).1
        simp only [proj_apply, heD, h4, if_false]
    rw [hclaim]
    exact hDc _ c'.2
  by_cases he₀ : e₀ ∈ D₁
  · right
    have hsub : D ⊆ D₁ := blockOf_subset C hD₁ he₀
    have hh : ∀ e, degreeOf e h = 0 := by
      intro e
      by_cases he : e ∈ D
      · have h1 := (Finset.mem_filter.1 (hsub he)).2
        have := hdeg e
        omega
      · exact (hdegD e he).2
    exact isUnit_of_degreeOf_zero hh0 hh
  · left
    have hc : IsCompatible C (D ∩ D₁ᶜ) :=
      compat_inter C (compat_blockOf C e₀) (compat_compl C hD₁)
    have hsub : D ⊆ D ∩ D₁ᶜ :=
      blockOf_subset C hc (Finset.mem_inter.2 ⟨mem_blockOf_self C e₀, Finset.mem_compl.2 he₀⟩)
    have hg : ∀ e, degreeOf e g = 0 := by
      intro e
      by_cases he : e ∈ D
      · have h1 := Finset.mem_compl.1 (Finset.mem_inter.1 (hsub he)).2
        have h2 : ¬ 0 < degreeOf e g := fun h2 => h1 (Finset.mem_filter.2 ⟨he, h2⟩)
        omega
      · exact (hdegD e he).1
    exact isUnit_of_degreeOf_zero hg0 hg


lemma assoc_prod_nonunit {w : ℕ} (D : Finset (Fin m)) (ℓ : Fin w → Word m) :
    Associated (∏ j ∈ univ.filter (fun j => ¬IsUnit (Qp C D (ℓ j))), Qp C D (ℓ j))
      (∏ j, Qp C D (ℓ j)) := by
  rw [← Finset.prod_filter_mul_prod_filter_not univ (fun j => IsUnit (Qp C D (ℓ j)))]
  have hu : IsUnit (∏ j ∈ univ.filter (fun j => IsUnit (Qp C D (ℓ j))), Qp C D (ℓ j)) := by
    apply Finset.prod_induction _ IsUnit (fun a b ha hb => ha.mul hb) isUnit_one
    intro j hj
    simp only [Finset.mem_filter] at hj
    exact hj.2
  exact (associated_unit_mul_left _ _ hu).symm

lemma count_eq_of_prod {w : ℕ} (e₀ : Fin m) (ℓ ℓ' : Fin w → Word m)
    (hprod : ∏ j, Qp C (blockOf C e₀) (ℓ j) = ∏ j, Qp C (blockOf C e₀) (ℓ' j)) (x : Word m) :
    cosetCount C (blockOf C e₀) ℓ x = cosetCount C (blockOf C e₀) ℓ' x := by
  set D := blockOf C e₀ with hD
  have hDc : IsCompatible C D := compat_blockOf C e₀
  have hassoc : ∀ y z : Word m, Associated (Qp C D y) (Qp C D z) ↔ proj D (y - z) ∈ C :=
    fun y z => ⟨proj_mem_of_associated C hDc, fun h => by rw [Qp_congr C D h]⟩
  -- the multisets of non-unit factors
  let N : Multiset (MvPolynomial (Fin m) ℚ) :=
    (univ.filter fun j => ¬IsUnit (Qp C D (ℓ j))).val.map fun j => Qp C D (ℓ j)
  let N' : Multiset (MvPolynomial (Fin m) ℚ) :=
    (univ.filter fun j => ¬IsUnit (Qp C D (ℓ' j))).val.map fun j => Qp C D (ℓ' j)
  have hirr : ∀ (ℓ₀ : Fin w → Word m),
      ∀ p ∈ ((univ.filter fun j => ¬IsUnit (Qp C D (ℓ₀ j))).val.map fun j => Qp C D (ℓ₀ j)),
        Irreducible p := by
    intro ℓ₀ p hp
    obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.1 hp
    have hj' : ¬IsUnit (Qp C D (ℓ₀ j)) := by
      simpa using (Finset.mem_filter.1 (Finset.mem_def.2 hj)).2
    rcases Qp_unit_or_irreducible C e₀ (ℓ₀ j) with h | h
    · exact absurd h hj'
    · exact h
  have hprodN : Associated N.prod N'.prod := by
    have h1 := assoc_prod_nonunit C D ℓ
    have h2 := assoc_prod_nonunit C D ℓ'
    rw [Finset.prod_eq_multiset_prod] at h1 h2
    rw [hprod] at h1
    exact h1.trans h2.symm
  have hrel := UniqueFactorizationMonoid.factors_unique (hirr ℓ) (hirr ℓ') hprodN
  have hmap := (Associates.rel_associated_iff_map_eq_map).1 hrel
  have hcardN : N.card = N'.card := by
    have := congrArg Multiset.card hmap
    simp only [Multiset.card_map] at this
    simp only [N, N', Multiset.card_map]
    exact this
  by_cases hx : IsUnit (Qp C D x)
  · -- unit case: count = number of unit factors
    have key : ∀ (ℓ₀ : Fin w → Word m), cosetCount C D ℓ₀ x =
        w - ((univ.filter fun j => ¬IsUnit (Qp C D (ℓ₀ j))).val.map fun j => Qp C D (ℓ₀ j)).card := by
      intro ℓ₀
      have e1 : (univ.filter fun j => proj D (ℓ₀ j - x) ∈ C) =
          univ.filter fun j => IsUnit (Qp C D (ℓ₀ j)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← hassoc]
        constructor
        · intro h; exact h.isUnit_iff.2 hx
        · intro h
          exact (associated_one_iff_isUnit.2 h).trans (associated_one_iff_isUnit.2 hx).symm
      unfold cosetCount
      rw [e1, Multiset.card_map, ← Finset.card_def]
      have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin w)))
        (fun j => IsUnit (Qp C D (ℓ₀ j)))
      rw [Finset.card_univ, Fintype.card_fin] at this
      omega
    rw [key ℓ, key ℓ']
    exact congrArg (w - ·) hcardN
  · -- non-unit case: count via multiplicity of the class of `Qp x`
    have key : ∀ (ℓ₀ : Fin w → Word m), cosetCount C D ℓ₀ x =
        (((univ.filter fun j => ¬IsUnit (Qp C D (ℓ₀ j))).val.map fun j => Qp C D (ℓ₀ j)).map
          Associates.mk).count (Associates.mk (Qp C D x)) := by
      intro ℓ₀
      rw [Multiset.map_map, Multiset.count_map]
      unfold cosetCount
      rw [← Finset.filter_val, Finset.card_def]
      congr 2
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
      rw [Associates.mk_eq_mk_iff_associated, ← hassoc]
      constructor
      · intro h
        exact ⟨fun hu => hx (h.isUnit_iff.1 hu), h.symm⟩
      · intro h
        exact h.2.symm
    rw [key ℓ, key ℓ']
    exact congrArg _ hmap

theorem law_to_profile {w : ℕ} (ℓ ℓ' : Fin w → Word m) (h : law C ℓ = law C ℓ') :
    profile C ℓ = profile C ℓ' := by
  funext D x
  obtain ⟨D, hD⟩ := D
  obtain ⟨e₀, rfl⟩ := (mem_blocks_iff C D).1 hD
  simp only [profile]
  exact count_eq_of_prod C e₀ ℓ ℓ' (prod_Qp_eq_of_law C h _) x

end LawToProfile

end P2M_d5cfb696

open P2M_d5cfb696 in
theorem solution {m : ℕ} (C : Submodule (ZMod 2) (Word m)) (w : ℕ) (hw : 0 < w)
    (ℓ ℓ' : Fin w → Word m) :
    law C ℓ = law C ℓ' ↔ profile C ℓ = profile C ℓ' :=
  ⟨law_to_profile C ℓ ℓ', law_eq_of_profile C ℓ ℓ'⟩
