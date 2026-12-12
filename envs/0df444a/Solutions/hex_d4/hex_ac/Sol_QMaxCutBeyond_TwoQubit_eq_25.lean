-- Prove2me | solution 1 for QMaxCutBeyond.TwoQubit.eq_25
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-12T02:14:23.474224+00:00
-- url     : https://prove2.me/submissions/13bb0cb8-0a5e-403e-bc75-d556f40b5f2a

import Definitions.hex_1a.hex_95.Def_QMaxCutBeyond_TwoQubit_Setting

open QMaxCutBeyond.TwoQubit
noncomputable section
set_option maxHeartbeats 800000

open Matrix
set_option autoImplicit false

variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
  {M : Finset (Sym2 (Fin n))}

private lemma partner_mem (M : Finset (Sym2 (Fin n))) (i : Fin n)
    (h : matchPartner M i ≠ i) : s(i, matchPartner M i) ∈ M := by
  unfold matchPartner at *
  split
  · exact (Classical.choose_spec ‹∃ j, j ≠ i ∧ s(i, j) ∈ M›).2
  · simp_all

private lemma partner_eq (hM : IsEdgeMatching M) {i j : Fin n} (h : i ≠ j)
    (hm : s(i,j) ∈ M) : matchPartner M i = j := by
  have hx : ∃ k, k ≠ i ∧ s(i,k) ∈ M := ⟨j, h.symm, hm⟩
  have he : s(i, hx.choose) = s(i, j) := by
    by_contra hn
    exact hM _ hx.choose_spec.2 _ hm hn i (by simp) (by simp)
  rw [matchPartner, dif_pos hx]
  exact (Sym2.eq_iff.mp he).elim (fun e => e.2) (fun e => False.elim (h e.1))

private lemma partner_inv (hM : IsEdgeMatching M) (i : Fin n) :
    matchPartner M (matchPartner M i) = i := by
  by_cases h : matchPartner M i = i
  · rw [h,h]
  · exact partner_eq hM h (by rw [Sym2.eq_swap]; exact partner_mem M i h)

private lemma fixed_free (hMG : M ⊆ G.edgeFinset) (hM : IsEdgeMatching M)
    (i : Fin n) (hi : matchPartner M i = i) : i ∈ uncovered M := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  intro e he hi'
  induction e using Sym2.ind with
  | _ a b =>
    have h := G.ne_of_adj (G.mem_edgeFinset.mp (hMG he))
    rcases Sym2.mem_iff.mp hi' with h' | h'
    · subst i; exact h (hi.symm.trans (partner_eq hM h he))
    · subst i; exact h.symm (hi.symm.trans (partner_eq hM h.symm (by rw [Sym2.eq_swap]; exact he)))

private lemma sing_norm (u v : Fin 2) :
    ‖singletAmp u v‖ ^ 2 = if u = v then 0 else (1/2:ℝ) := by
  fin_cases u <;> fin_cases v <;>
    norm_num [singletAmp, inv_pow, Real.sq_sqrt, sq_abs, one_div]


private def amp (M : Finset (Sym2 (Fin n))) (z : ↥(uncovered M) → Fin 2)
    (i : Fin n) (x : Config n) : ℂ :=
  if matchPartner M i = i then
    (if h : i ∈ uncovered M then (if x i = z ⟨i,h⟩ then 1 else 0) else 0)
  else if i < matchPartner M i then singletAmp (x i) (x (matchPartner M i)) else 1

private lemma expand_amp (M : Finset (Sym2 (Fin n))) (z : ↥(uncovered M) → Fin 2)
    (x : Config n) : matchingState M z x = ∏ i, amp M z i x := rfl

private def rate (M : Finset (Sym2 (Fin n))) (i : Fin n) : ℝ :=
  if matchPartner M i = i then 1/2 else if i < matchPartner M i then 1/4 else 1

private def toggle {ι : Type} (P : ι → Prop) [DecidablePred P]
    (x : ι → Fin 2) (k : ι) := if P k then 1 - x k else x k

private lemma toggle_sum {ι : Type} [Fintype ι] [DecidableEq ι] (P : ι → Prop) [DecidablePred P]
    (f : (ι → Fin 2) → ℝ) :
    (∑ x, f (toggle P x)) = ∑ x, f x := by
  have inv : Function.Involutive (toggle P) := by
    intro x
    funext k
    by_cases h : P k <;> simp [toggle,h]
  exact Fintype.sum_equiv (Equiv.ofBijective _ inv.bijective) _ _ (fun _ => rfl)

private lemma amp_mean (hMG : M ⊆ G.edgeFinset) (hM : IsEdgeMatching M)
    (z : ↥(uncovered M) → Fin 2) (i : Fin n) (x : Config n) :
    ‖amp M z i x‖ ^ 2 + ‖amp M z i (toggle (· = i) x)‖ ^ 2 = 2 * rate M i := by
  unfold amp rate
  by_cases hi : matchPartner M i = i
  · have hu := fixed_free hMG hM i hi
    simp only [if_pos hi, dif_pos hu, toggle, if_true]
    generalize x i = a
    generalize z ⟨i,hu⟩ = b
    fin_cases a <;> fin_cases b <;> norm_num
  simp only [if_neg hi]
  by_cases hl : i < matchPartner M i
  · simp only [if_pos hl, toggle, if_true, if_neg hi, sing_norm]
    generalize x i = a
    generalize x (matchPartner M i) = b
    fin_cases a <;> fin_cases b <;> norm_num
  norm_num [hl]

private lemma amp_other (hM : IsEdgeMatching M) (z : ↥(uncovered M) → Fin 2)
    {i k : Fin n} (hki : k ≠ i) (x : Config n) :
    amp M z k (toggle (· = i) x) = amp M z k x ∨ matchPartner M i < i := by
  by_cases hp : matchPartner M k = i
  · have hk := partner_inv hM k
    rw [hp] at hk
    rcases lt_or_gt_of_ne hki with hl|hl
    · exact Or.inr (hk.symm ▸ hl)
    · left; simp [amp,hp,hl.ne,not_lt.mpr hl.le]
  left; simp [amp,toggle,hki,hp]

private lemma mass_sum (hMG : M ⊆ G.edgeFinset) (hM : IsEdgeMatching M)
    (z : ↥(uncovered M) → Fin 2) (s : Finset (Fin n)) :
    (∑ x : Config n, ∏ k ∈ s, ‖amp M z k x‖^2) = (∏ i ∈ s, rate M i) * (2:ℝ)^n := by
  induction s using Finset.induction_on with
  | empty => simp [Config]
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    by_cases hl : matchPartner M i < i
    · simp only [rate,amp, if_neg hl.ne, if_neg (not_lt.mpr hl.le), norm_one, one_pow, one_mul] at *
      exact ih
    let f (x : Config n) := ∏ k ∈ s, ‖amp M z k x‖^2
    let g (x : Config n) := ‖amp M z i x‖^2 * f x
    have hv (x : Config n) : f (toggle (· = i) x) = f x := by
      apply Finset.prod_congr rfl
      intro k hk
      rw [(amp_other hM z (show k ≠ i from fun h => hi (h ▸ hk)) x).resolve_right hl]
    have step (x : Config n) : g x + g (toggle (· = i) x) = (2 * rate M i) * f x := by
      dsimp only [g]
      rw [hv, ← add_mul, amp_mean hMG hM]
    have he := Finset.sum_congr (s₁ := Finset.univ) rfl (fun x _ => step x)
    rw [Finset.sum_add_distrib, toggle_sum, ← Finset.mul_sum] at he
    change (∑ x, f x) = _ at ih
    rw [ih] at he
    change (∑ x, g x) = _
    linarith only [he]

private lemma unit_matching (hMG : M ⊆ G.edgeFinset) (hM : IsEdgeMatching M)
    (z : ↥(uncovered M) → Fin 2) : IsUnitState (matchingState M z) := by
  have hr (i : Fin n) : rate M i * rate M (matchPartner M i) = 1/4 := by
    rcases lt_trichotomy i (matchPartner M i) with h|h|h
    · norm_num [rate,partner_inv hM,h,h.ne,h.ne',not_lt.mpr h.le]
    · rw [← h]
      norm_num [rate,h.symm]
    · norm_num [rate,partner_inv hM,h,h.ne,h.ne',not_lt.mpr h.le]
  let R := ∏ i, rate M i
  have hR : R^2 = (1/4:ℝ)^n := by
    have hp : (∏ i, rate M (matchPartner M i)) = R :=
      Fintype.prod_equiv (Equiv.ofBijective (matchPartner M) (Function.Involutive.bijective (partner_inv hM))) _ _
        (fun _ => rfl)
    rw [sq]
    conv_lhs => rhs; rw [← hp]
    unfold R
    rw [← Finset.prod_mul_distrib]
    simp [hr]
  unfold IsUnitState
  simp only [expand_amp, norm_prod, ← Finset.prod_pow]
  have hnonneg := Finset.sum_nonneg (s := Finset.univ) (fun (x : Config n) _ =>
    Finset.prod_nonneg (s := Finset.univ) (fun (i : Fin n) _ => sq_nonneg ‖amp M z i x‖))
  rw [mass_sum hMG hM z] at hnonneg ⊢
  change R * 2^n = _
  have hh : (R * 2^n)^2 = 1 := by
    rw [mul_pow,hR,← pow_mul, Nat.mul_comm, pow_mul, ← mul_pow]
    norm_num
  change 0 ≤ R * 2^n at hnonneg
  nlinarith

private lemma on_action (i : Fin n) (σ : Matrix (Fin 2) (Fin 2) ℂ) (ψ : Config n → ℂ)
    (x : Config n) :
    ((onSite i σ) *ᵥ ψ) x = ∑ b, σ (x i) b * ψ (Function.update x i b) := by
  rw [Matrix.mulVec, dotProduct]
  let f (y : Config n) := onSite i σ x y * ψ y
  change (∑ y, f y) = _
  calc
    _ = ∑ b : Fin 2, ∑ y, if y i = b then f y else 0 := by
      rw [Finset.sum_comm]; simp
    _ = _ := by
      refine Finset.sum_congr rfl ?_
      intro b _
      rw [Finset.sum_eq_single (Function.update x i b)]
      · have hx : ∀ j, j ≠ i → x j = Function.update x i b j := fun j h => by simp [h]
        simp only [f,onSite, if_pos hx, mul_one, Function.update_self, if_true]
      · intro y _ hy
        by_cases h : y i = b
        · have hne : ¬ (∀ j, j ≠ i → x j = y j) := by
            intro hh
            apply hy
            funext k
            by_cases hk : k = i
            · simp [hk,h]
            · simp [hk,hh k hk]
          simp [f,onSite,hne]
        · simp [h]
      · simp

private lemma edge_action (i j : Fin n) (h : i ≠ j) (ψ : Config n → ℂ) (x : Config n) :
    ((edgeTerm i j) *ᵥ ψ) x = ψ x - ψ (x ∘ Equiv.swap i j) := by
  have hx : Function.update (Function.update x i (x i)) j (x j) = x := by simp
  have hy : Function.update (Function.update x i (x j)) j (x i) = x ∘ Equiv.swap i j := by
    funext k
    by_cases hki : k = i
    · simp [hki,h]
    by_cases hkj : k = j
    · simp [hkj]
    simp [hki,hkj,Equiv.swap_apply_of_ne_of_ne hki hkj]
  unfold edgeTerm
  simp only [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
    ← Matrix.mulVec_mulVec, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    on_action, Function.update_of_ne h.symm, Fin.sum_univ_two]
  conv_rhs => rw [← hy]
  conv_rhs => lhs; rw [← hx]
  conv_lhs => rhs; lhs; lhs; lhs; rw [← hx]
  generalize x i = a
  generalize x j = b
  fin_cases a <;> fin_cases b <;>
    norm_num [pauliX,pauliY,pauliZ] <;> ring_nf <;> rw [Complex.I_sq] <;> ring

private lemma anti_pair (hM : IsEdgeMatching M) (z : ↥(uncovered M) → Fin 2)
    {i j : Fin n} (hl : i < j) (hm : s(i,j) ∈ M) (x : Config n) :
    matchingState M z (x ∘ Equiv.swap i j) = - matchingState M z x := by
  have hi := partner_eq hM hl.ne hm
  have hj := partner_eq hM hl.ne' (show s(j,i) ∈ M by rw [Sym2.eq_swap]; exact hm)
  rw [expand_amp, expand_amp, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun k => amp M z k x) (Finset.mem_univ i), ← neg_mul]
  congr 1
  · have hs (a b : Fin 2) : singletAmp a b = -singletAmp b a := by
      fin_cases a <;> fin_cases b <;> simp [singletAmp]
    simp [amp,hi,hl,hl.ne',hs (x j) (x i)]
  · apply Finset.prod_congr rfl
    intro k hk
    have hki := (Finset.mem_erase.mp hk).1
    by_cases hkj : k = j
    · simp [hkj,amp,hj,hl.ne,not_lt.mpr hl.le]
    have H (a b : Fin n) (h : matchPartner M a = b) (hne : k ≠ b) :
        matchPartner M k ≠ a := by
      intro he
      apply hne
      rw [← h, ← he, partner_inv hM]
    simp [amp, Equiv.swap_apply_of_ne_of_ne hki hkj,
      Equiv.swap_apply_of_ne_of_ne (H i j hi hkj) (H j i hj hki)]

private lemma anti (hM : IsEdgeMatching M) (z : ↥(uncovered M) → Fin 2)
    {i j : Fin n} (hne : i ≠ j) (hm : s(i,j) ∈ M) (x : Config n) :
    matchingState M z (x ∘ Equiv.swap i j) = - matchingState M z x := by
  rcases lt_or_gt_of_ne hne with h|h
  · exact anti_pair hM z h hm x
  · rw [Equiv.swap_comm]
    exact anti_pair hM z h (by rw [Sym2.eq_swap]; exact hm) x

private lemma same_swap (x : Config n) {i j : Fin n} (he : x i = x j) :
    x ∘ Equiv.swap i j = x := by
  funext k
  by_cases hi : k = i
  · simp [hi,he]
  by_cases hj : k = j
  · simp [hj,he]
  simp [Equiv.swap_apply_of_ne_of_ne hi hj]

private lemma support (hM : IsEdgeMatching M) (z : ↥(uncovered M) → Fin 2)
    {x : Config n} (hx : matchingState M z x ≠ 0) (i : Fin n) :
    (∀ h : i ∈ uncovered M, x i = z ⟨i,h⟩) ∧
    (matchPartner M i ≠ i → x i ≠ x (matchPartner M i)) := by
  constructor
  · intro hu
    have hf : matchPartner M i = i := by
      by_contra h
      exact (Finset.mem_filter.mp hu).2 _ (partner_mem M i h) (by simp)
    by_contra hn
    apply hx
    rw [expand_amp]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [amp,hf,hu,hn])
  · intro hp he
    have hh := anti hM z hp.symm (partner_mem M i hp) x
    rw [same_swap x he] at hh
    apply hx
    apply (mul_eq_zero.mp (show (2:ℂ) * matchingState M z x = 0 from by
      rw [two_mul,← eq_neg_iff_add_eq_zero]; exact hh)).resolve_left two_ne_zero

private lemma norm_id (a : ℂ) : (star a * a).re = ‖a‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply]

private lemma pair_energy (hMG : M ⊆ G.edgeFinset) (hM : IsEdgeMatching M)
    {i j : Fin n} (hne : i ≠ j) (hm : s(i,j) ∈ M) (z : ↥(uncovered M) → Fin 2) :
    energy (edgeTerm i j) (matchingState M z) = 2 := by
  unfold energy
  simp only [dotProduct, Complex.re_sum, edge_action i j hne, anti hM z hne hm,
    Pi.star_apply, sub_neg_eq_add, mul_add, Complex.add_re, norm_id]
  have hu := unit_matching hMG hM z
  unfold IsUnitState at hu
  rw [Finset.sum_add_distrib, hu]
  norm_num

private lemma cross_energy (hMG : M ⊆ G.edgeFinset) (hM : IsEdgeMatching M)
    {i j : Fin n} (hne : i ≠ j) (hm : s(i,j) ∉ M) (z : ↥(uncovered M) → Fin 2) :
    energy (edgeTerm i j) (matchingState M z) =
      ∑ x : Config n, if x i = x j then 0 else ‖matchingState M z x‖^2 := by
  have hpj : matchPartner M i ≠ j := by
    intro h
    apply hm
    rw [← h]
    exact partner_mem M i (h ▸ hne.symm)
  unfold energy
  simp only [dotProduct, Complex.re_sum, edge_action i j hne, Pi.star_apply]
  apply Finset.sum_congr rfl
  intro x _
  by_cases he : x i = x j
  · simp [he,same_swap x he]
  rw [if_neg he]
  by_cases hx : matchingState M z x = 0
  · simp [hx]
  have hzero : matchingState M z (x ∘ Equiv.swap i j) = 0 := by
    by_contra hy
    by_cases hf : matchPartner M i = i
    · have hu := fixed_free hMG hM i hf
      have ha := (support hM z hx i).1 hu
      have hb := (support hM z hy i).1 hu
      simp only [Function.comp_apply, Equiv.swap_apply_left] at hb
      exact he (ha.trans hb.symm)
    · have ha := (support hM z hx i).2 hf
      have hb := (support hM z hy i).2 hf
      simp only [Function.comp_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne hf hpj] at hb
      omega
  rw [hzero,sub_zero,norm_id]

private lemma fixed_toggle (hM : IsEdgeMatching M)
    (z : ↥(uncovered M) → Fin 2) {i : Fin n} (hf : matchPartner M i = i) (x : Config n) :
    matchingState M (toggle (fun k => k.val = i) z) (toggle (· = i) x) =
      matchingState M z x := by
  rw [expand_amp,expand_amp]
  apply Finset.prod_congr rfl
  intro k _
  by_cases hk : k = i
  · subst k
    by_cases hu : i ∈ uncovered M <;> simp [amp,hf,hu,toggle]
  · have hn : matchPartner M k ≠ i := by
      intro he
      apply hk
      rw [← hf, ← he, partner_inv hM]
    simp [amp,hk,hn,toggle]

private lemma swap_sum (i k : Fin n) (f : Config n → ℝ) :
    (∑ x, f (x ∘ Equiv.swap i k)) = ∑ x, f x := by
  let e : Config n ≃ Config n :=
    ⟨fun x => x ∘ Equiv.swap i k, fun x => x ∘ Equiv.swap i k,
      fun x => by funext j; simp, fun x => by funext j; simp⟩
  exact e.sum_comp f

private lemma cross_average (hMG : M ⊆ G.edgeFinset) (hM : IsEdgeMatching M)
    {i j : Fin n} (hne : i ≠ j) (hm : s(i,j) ∉ M) :
    (∑ z, energy (edgeTerm i j) (matchingState M z)) = 2^(uncovered M).card * (1/2:ℝ) := by
  let Z := ↥(uncovered M) → Fin 2
  let f (z : Z) (x : Config n) : ℝ := if x i = x j then 0 else ‖matchingState M z x‖^2
  let A := ∑ z, ∑ x, f z x
  have twice : A + A = ∑ z, ∑ x, ‖matchingState M z x‖^2 := by
    by_cases hf : matchPartner M i = i
    · let T (z : Z) := toggle (fun k => k.val = i) z
      let U (x : Config n) := toggle (· = i) x
      have inv : (∑ z, ∑ x, f (T z) (U x)) = A := by
        simp only [U,T,toggle_sum]
        exact toggle_sum (fun k : ↥(uncovered M) => k.val = i) (fun z => ∑ x, f z x)
      conv_lhs => rhs; rw [← inv]
      dsimp only [A]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro z _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      dsimp only [f,T,U]
      rw [fixed_toggle hM z hf x]
      simp only [toggle, if_true, if_neg hne.symm]
      generalize x i = a
      generalize x j = b
      fin_cases a <;> fin_cases b <;> norm_num
    · let k := matchPartner M i
      have hkj : k ≠ j := by
        intro he
        apply hm
        rw [← he]
        exact partner_mem M i hf
      have inv : (∑ z, ∑ x, f z (x ∘ Equiv.swap i k)) = A := by
        simp only [swap_sum,A]
      conv_lhs => rhs; rw [← inv]
      dsimp only [A]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro z _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      dsimp only [f]
      rw [anti hM z (Ne.symm hf) (partner_mem M i hf), norm_neg]
      simp only [Function.comp_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne hne.symm hkj.symm]
      by_cases hx : matchingState M z x = 0
      · simp [hx]
      have hd : x i ≠ x k := (support hM z hx i).2 hf
      by_cases he : x i = x j
      · rw [if_pos he, if_neg (show x k ≠ x j by omega), zero_add]
      · rw [if_neg he, if_pos (show x k = x j by omega), add_zero]
  have hu (z : Z) : (∑ x, ‖matchingState M z x‖^2) = 1 := unit_matching hMG hM z
  simp only [hu, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at twice
  simp at twice
  simp only [cross_energy hMG hM hne hm]
  change A = _
  linarith only [twice]

private lemma edge_totals (hMG : M ⊆ G.edgeFinset) (hM : IsEdgeMatching M)
    {i j : Fin n} (hne : i ≠ j) :
    (∑ z, energy (edgeTerm i j) (matchingState M z)) =
      2^(uncovered M).card * ((if s(i,j) ∈ M then 3/2 else 0) + (1/2:ℝ)) := by
  by_cases hm : s(i,j) ∈ M
  · simp only [pair_energy hMG hM hne hm, if_pos hm]
    norm_num
  · simpa [hm] using cross_average hMG hM hne hm

private lemma energy_sum {ι : Type} (s : Finset ι) (A : ι → Op n) (ψ : Config n → ℂ) :
    energy (∑ i ∈ s, A i) ψ = ∑ i ∈ s, energy (A i) ψ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [energy]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
    simp only [energy, Matrix.add_mulVec, dotProduct_add, Complex.add_re]

-- Ordered edge reindexing as in the proof of weighted_eq_15
-- (Prove2Me 425fc71c-3745-45e8-84ac-f58ca1a3bf6b).
private lemma reindex_edges (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (r : Sym2 (Fin n) → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, if i < j ∧ G.Adj i j then r s(i,j) else 0) =
      ∑ e ∈ G.edgeFinset, r e := by
  rw [← Fintype.sum_prod_type (f := fun p : Fin n × Fin n =>
      if p.1 < p.2 ∧ G.Adj p.1 p.2 then r s(p.1,p.2) else 0), ← Finset.sum_filter]
  refine Finset.sum_bij (fun p _ => s(p.1,p.2)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp
    exact G.mem_edgeFinset.mpr (Finset.mem_filter.mp hp).2.2
  · rintro ⟨i,j⟩ hp ⟨k,l⟩ hq he
    have h1 : i < j := (Finset.mem_filter.mp hp).2.1
    have h2 : k < l := (Finset.mem_filter.mp hq).2.1
    change s(i,j) = s(k,l) at he
    rcases Sym2.eq_iff.mp he with ⟨a,b⟩|⟨a,b⟩
    · exact Prod.ext a b
    · omega
  · intro e he
    induction e using Sym2.ind with
    | _ i j =>
      have hadj : G.Adj i j := G.mem_edgeFinset.mp he
      rcases lt_or_gt_of_ne hadj.ne with h|h
      · exact ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,hadj⟩,rfl⟩
      · exact ⟨(j,i),Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,hadj.symm⟩,Sym2.eq_swap⟩

theorem solution {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Sym2 (Fin n) → ℝ) (_hw : ∀ e, 0 ≤ w e)
    (M : Finset (Sym2 (Fin n))) (hMG : M ⊆ G.edgeFinset) (hM : IsEdgeMatching M) :
    (∑ z : ↥(uncovered M) → Fin 2, energy (hamiltonian G w) (matchingState M z)) /
        (2 : ℝ) ^ (uncovered M).card =
      3 / 2 * (∑ e ∈ M, w e) + 1 / 2 * totalWeight G w := by
  let D : ℝ := 2^(uncovered M).card
  let r (e : Sym2 (Fin n)) := D * ((if e ∈ M then 3/2 * w e else 0) + 1/2 * w e)
  have hs : (∑ z, energy (hamiltonian G w) (matchingState M z)) = ∑ e ∈ G.edgeFinset, r e := by
    rw [← reindex_edges G r]
    simp only [hamiltonian, energy_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro j _
    by_cases h : i < j ∧ G.Adj i j
    · simp only [if_pos h]
      have he (ψ : Config n → ℂ) :
          energy ((w s(i,j) : ℂ) • edgeTerm i j) ψ = w s(i,j) * energy (edgeTerm i j) ψ := by
        rw [energy,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul,Complex.re_ofReal_mul]
        rfl
      simp only [he]
      rw [← Finset.mul_sum,edge_totals hMG hM h.1.ne]
      dsimp only [r,D]
      split <;> ring
    · simp [h,energy]
  rw [hs, div_eq_iff (by positivity)]
  dsimp only [r]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_filter]
  have hf : G.edgeFinset.filter (· ∈ M) = M := by
    ext e
    simp only [Finset.mem_filter, and_iff_right_iff_imp]
    exact fun he => hMG he
  rw [hf, ← Finset.mul_sum, ← Finset.mul_sum, mul_comm D]
  rfl

