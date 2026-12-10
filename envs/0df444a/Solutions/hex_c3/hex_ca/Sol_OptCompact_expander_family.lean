-- Prove2me | solution 1 for OptCompact.expander_family
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-09T21:59:55.679992+00:00
-- url     : https://prove2.me/submissions/71fd6f3d-d2f3-4255-9140-bddf20367f50

import Mathlib
import Definitions.hex_50.hex_15.Def_OptCompact
import Definitions.hex_00.hex_54.Def_GirvingAKS_MGG_Spectral
import Definitions.hex_cc.hex_e4.Def_GirvingAKS_Graph_Square
import Definitions.hex_d6.hex_c6.Def_GirvingAKS_Halver_Mixing
import Definitions.hex_cd.hex_9d.Def_GirvingAKS_Konig_Defs

/-! Bipartite expanders (Theorem 5.2) from Girving's MGG graphs. -/

namespace OptCompactLib

open OptCompact Finset

section Typed

variable {V P : Type} [Fintype V] [Fintype P] [DecidableEq V]

/-- Typed edge count. -/
def edgesT (nbr : V → P → V) (S T : Finset V) : ℕ :=
  (univ.filter fun x : V × P => x.1 ∈ S ∧ nbr x.1 x.2 ∈ T).card

/-- Typed mixing property. -/
def MixingT (nbr : V → P → V) (ε : ℝ) : Prop :=
  ∀ S T : Finset V, |(edgesT nbr S T : ℝ) - (Fintype.card P : ℝ) * S.card * T.card /
    Fintype.card V| ≤ ε * Fintype.card P * Real.sqrt (S.card * T.card)

/-- Transfer a typed regular mixing graph to a `BipGraph`. -/
theorem bip_of_typed {n d : ℕ} (eV : V ≃ Fin n) (eP : P ≃ Fin d) (nbr : V → P → V)
    (hreg : ∀ v, (univ.filter fun x : V × P => nbr x.1 x.2 = v).card = d) {ε : ℝ}
    (hmix : MixingT nbr ε) : ∃ G : BipGraph n d, G.Mixing ε := by
  have hcV : Fintype.card V = n := by simpa using Fintype.card_congr eV
  have hcP : Fintype.card P = d := by simpa using Fintype.card_congr eP
  let e2 : V × P ≃ Fin n × Fin d := eV.prodCongr eP
  have hregG : ∀ v : Fin n, (univ.filter fun e : Fin n × Fin d =>
      eV (nbr (eV.symm e.1) (eP.symm e.2)) = v).card = d := by
    intro v
    refine Eq.trans ?_ (hreg (eV.symm v))
    apply Finset.card_bij (fun x _ => e2.symm x)
    · intro x hx; simp only [mem_filter, mem_univ, true_and] at hx ⊢
      simp [e2, ← hx]
    · intro a _ b _ h; exact e2.symm.injective h
    · intro y hy; refine ⟨e2 y, ?_, by simp⟩
      simp only [mem_filter, mem_univ, true_and] at hy ⊢
      simp [e2, hy]
  refine ⟨⟨fun u i => eV (nbr (eV.symm u) (eP.symm i)), hregG⟩, ?_⟩
  intro S T
  have hE : BipGraph.edges ⟨fun u i => eV (nbr (eV.symm u) (eP.symm i)), hregG⟩ S T =
      edgesT nbr (S.map eV.symm.toEmbedding) (T.map eV.symm.toEmbedding) := by
    unfold BipGraph.edges edgesT
    apply Finset.card_bij (fun x _ => e2.symm x)
    · intro x hx; simp only [mem_filter, mem_univ, true_and, mem_map_equiv] at hx ⊢
      simp [e2]; simpa using hx
    · intro a _ b _ h; exact e2.symm.injective h
    · intro y hy; refine ⟨e2 y, ?_, by simp⟩
      simp only [mem_filter, mem_univ, true_and, mem_map_equiv] at hy ⊢
      simpa [e2] using hy
  have := hmix (S.map eV.symm.toEmbedding) (T.map eV.symm.toEmbedding)
  simp only [card_map, hcV, hcP] at this
  rw [hE]; exact this

end Typed

/-! ### Complete bipartite multigraph -/

theorem complete_mixing (N q : ℕ) (hN : 0 < N) :
    MixingT (V := Fin N) (P := Fin N × Fin q) (fun _ p => p.1) 0 := by
  intro S T
  have hE : edgesT (V := Fin N) (P := Fin N × Fin q) (fun _ p => p.1) S T = S.card * (T.card * q) := by
    unfold edgesT
    have : (univ.filter fun x : Fin N × (Fin N × Fin q) => x.1 ∈ S ∧ x.2.1 ∈ T) =
        S ×ˢ (T ×ˢ univ) := by ext x; simp
    rw [this]; simp [card_product]
  rw [hE]
  simp only [Fintype.card_prod, Fintype.card_fin]
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  push_cast
  rw [show (N : ℝ) * q * S.card * T.card / N = S.card * (T.card * q) by field_simp]
  simp

/-! ### Blow-up of a regular graph -/

section Blowup

variable {N D : ℕ} (H : RegularGraph N D) (r t : ℕ)

/-- Vertex `(u,b)`, port `(i,c,e)` goes to `(nbr u i, c)`. -/
def blowNbr : Fin N × Fin r → Fin D × Fin r × Fin t → Fin N × Fin r :=
  fun x p => (H.neighbor x.1 p.1, p.2.1)

theorem blow_regular (v : Fin N × Fin r) :
    (univ.filter fun x : (Fin N × Fin r) × (Fin D × Fin r × Fin t) =>
      blowNbr H r t x.1 x.2 = v).card = D * r * t := by
  have hf := H.neighbor_fiber_card v.1
  have hc : D * r * t = (((univ ×ˢ univ).filter fun vp : Fin N × Fin D =>
      H.neighbor vp.1 vp.2 = v.1) ×ˢ (univ : Finset (Fin r × Fin t))).card := by
    rw [card_product, hf]; simp [Nat.mul_assoc]
  rw [hc]; symm
  apply Finset.card_bij (fun y _ => ((y.1.1, y.2.1), (y.1.2, v.2, y.2.2)))
  · rintro ⟨⟨u, i⟩, ⟨b, e⟩⟩ hy
    simp only [mem_product, mem_filter, mem_univ, true_and, and_true] at hy
    simp only [mem_filter, mem_univ, true_and]
    show (H.neighbor u i, v.2) = v
    exact Prod.ext hy rfl
  · rintro ⟨⟨u, i⟩, ⟨b, e⟩⟩ _ ⟨⟨u', i'⟩, ⟨b', e'⟩⟩ _ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl, -, rfl⟩ := h; rfl
  · rintro ⟨⟨u, b⟩, ⟨i, c, e⟩⟩ hx
    simp only [mem_filter, mem_univ, true_and, blowNbr, Prod.ext_iff] at hx
    obtain ⟨h1, h2⟩ := hx
    refine ⟨((u, i), (b, e)), ?_, ?_⟩
    · simp only [mem_product, mem_filter, mem_univ, true_and, and_true]; exact h1
    · subst h2; rfl

/-- Edge count of the blow-up in terms of slices. -/
theorem blow_edges (S T : Finset (Fin N × Fin r)) :
    (edgesT (blowNbr H r t) S T : ℝ) =
      t * ∑ b : Fin r, ∑ c : Fin r,
        ((∑ v ∈ univ.filter (fun u => (u, b) ∈ S),
          (univ.filter fun i : Fin D => H.neighbor v i ∈ univ.filter (fun u => (u, c) ∈ T)).card
          : ℕ) : ℝ) := by
  unfold edgesT blowNbr
  rw [card_filter]
  push_cast
  simp only [Fintype.sum_prod_type]
  -- LHS: ∑ u ∑ b ∑ i ∑ c ∑ e [(u,b)∈S ∧ (nbr u i, c) ∈ T]
  have h1 : ∀ (u : Fin N) (b : Fin r) (i : Fin D) (c : Fin r),
      (∑ _e : Fin t, if (u, b) ∈ S ∧ (H.neighbor u i, c) ∈ T then (1 : ℝ) else 0) =
        t * ((if (u, b) ∈ S then 1 else 0) * (if (H.neighbor u i, c) ∈ T then 1 else 0)) := by
    intro u b i c; rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    congr 1; split_ifs <;> simp_all
  simp only [h1]
  have h2 : ∀ (b c : Fin r), (∑ v ∈ univ.filter (fun u => (u, b) ∈ S),
      ((univ.filter fun i : Fin D => H.neighbor v i ∈ univ.filter (fun u => (u, c) ∈ T)).card
        : ℝ)) = ∑ u : Fin N, ∑ i : Fin D,
          ((if (u, b) ∈ S then 1 else 0) * (if (H.neighbor u i, c) ∈ T then 1 else 0)) := by
    intro b c
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro u _
    split_ifs with hu
    · rw [card_filter]; push_cast; apply Finset.sum_congr rfl; intro i _; simp
    · simp
  simp only [h2]
  calc ∑ u : Fin N, ∑ b : Fin r, ∑ i : Fin D, ∑ c : Fin r,
        (t : ℝ) * ((if (u, b) ∈ S then 1 else 0) * (if (H.neighbor u i, c) ∈ T then 1 else 0))
      = ∑ b : Fin r, ∑ u : Fin N, ∑ i : Fin D, ∑ c : Fin r,
        (t : ℝ) * ((if (u, b) ∈ S then 1 else 0) * (if (H.neighbor u i, c) ∈ T then 1 else 0)) :=
        Finset.sum_comm
    _ = ∑ b : Fin r, ∑ c : Fin r, ∑ u : Fin N, ∑ i : Fin D,
        (t : ℝ) * ((if (u, b) ∈ S then 1 else 0) * (if (H.neighbor u i, c) ∈ T then 1 else 0)) := by
        apply Finset.sum_congr rfl; intro b _
        exact (Finset.sum_congr rfl fun u _ => Finset.sum_comm).trans Finset.sum_comm
    _ = _ := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro c _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u _
        rw [Finset.mul_sum]

end Blowup

theorem sqrt_sum_le (r : ℕ) (a : Fin r → ℝ) (ha : ∀ b, 0 ≤ a b) :
    ∑ b, Real.sqrt (a b) ≤ Real.sqrt (r * ∑ b, a b) := by
  apply Real.le_sqrt_of_sq_le
  have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin r))) (f := fun b => Real.sqrt (a b))
  simp only [card_univ, Fintype.card_fin] at this
  calc (∑ b, Real.sqrt (a b)) ^ 2 ≤ r * ∑ b, Real.sqrt (a b) ^ 2 := by exact_mod_cast this
    _ = r * ∑ b, a b := by congr 1; apply Finset.sum_congr rfl; intro b _; rw [Real.sq_sqrt (ha b)]

theorem sqrt_rr (r A B : ℝ) (hr : 0 ≤ r) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    Real.sqrt (r * A) * Real.sqrt (r * B) = r * Real.sqrt (A * B) := by
  rw [← Real.sqrt_mul (mul_nonneg hr hA), show r * A * (r * B) = r ^ 2 * (A * B) by ring,
    Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr]

set_option maxHeartbeats 1000000 in
theorem blow_mixing {N D : ℕ} (H : RegularGraph N D) (r t : ℕ) (hD : 0 < D) {ε : ℝ}
    (hε : spectralGap H ≤ ε) : MixingT (blowNbr H r t) ε := by
  intro S T
  set Sb : Fin r → Finset (Fin N) := fun b => univ.filter (fun u => (u, b) ∈ S)
  set Tc : Fin r → Finset (Fin N) := fun c => univ.filter (fun u => (u, c) ∈ T)
  set X : Fin r → Fin r → ℝ := fun b c => ((∑ v ∈ Sb b,
      (univ.filter fun i : Fin D => H.neighbor v i ∈ Tc c).card : ℕ) : ℝ)
  have hcardS : (S.card : ℝ) = ∑ b, ((Sb b).card : ℝ) := by
    have : S.card = ∑ b, (Sb b).card := by
      rw [← Finset.card_sigma]
      apply Finset.card_bij (fun x _ => (⟨x.2, x.1⟩ : Σ _ : Fin r, Fin N))
      · intro x hx; simp [Sb, hx]
      · intro a _ b _ h; simp only [Sigma.mk.inj_iff] at h; ext <;> simp_all
      · intro y hy; refine ⟨(y.2, y.1), ?_, rfl⟩; simp [Sb] at hy; exact hy
    exact_mod_cast this
  have hcardT : (T.card : ℝ) = ∑ c, ((Tc c).card : ℝ) := by
    have : T.card = ∑ c, (Tc c).card := by
      rw [← Finset.card_sigma]
      apply Finset.card_bij (fun x _ => (⟨x.2, x.1⟩ : Σ _ : Fin r, Fin N))
      · intro x hx; simp [Tc, hx]
      · intro a _ b _ h; simp only [Sigma.mk.inj_iff] at h; ext <;> simp_all
      · intro y hy; refine ⟨(y.2, y.1), ?_, rfl⟩; simp [Tc] at hy; exact hy
    exact_mod_cast this
  have hE := blow_edges H r t S T
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hEML : ∀ b c, |X b c - D * (Sb b).card * (Tc c).card / N| ≤
      ε * D * Real.sqrt ((Sb b).card * (Tc c).card) := by
    intro b c
    have h := expander_mixing_lemma H (Sb b) (Tc c)
    have h' : |X b c / D - (Sb b).card * (Tc c).card / N| ≤
        ε * Real.sqrt ((Sb b).card * (Tc c).card) :=
      h.trans (mul_le_mul_of_nonneg_right hε (Real.sqrt_nonneg _))
    have : X b c - D * (Sb b).card * (Tc c).card / N =
        D * (X b c / D - (Sb b).card * (Tc c).card / N) := by field_simp
    rw [this, abs_mul, abs_of_pos hD']
    calc D * |X b c / D - _| ≤ D * (ε * Real.sqrt ((Sb b).card * (Tc c).card)) :=
          mul_le_mul_of_nonneg_left h' hD'.le
      _ = _ := by ring
  have hε0 : 0 ≤ ε := (spectralGap_nonneg H).trans hε
  have hE' : (edgesT (blowNbr H r t) S T : ℝ) = t * ∑ b, ∑ c, X b c := by rw [hE]
  rw [show Fintype.card (Fin D × Fin r × Fin t) = D * r * t by simp [Nat.mul_assoc],
    show Fintype.card (Fin N × Fin r) = N * r by simp]
  rw [hE', hcardS, hcardT]
  push_cast
  rcases Nat.eq_zero_or_pos r with hr | hr
  · subst hr; simp
  rcases Nat.eq_zero_or_pos t with ht | ht
  · subst ht; simp
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hS : ∑ b, ∑ c, ((D : ℝ) * (Sb b).card * (Tc c).card / N) =
      D / N * ((∑ b, ((Sb b).card : ℝ)) * ∑ c, ((Tc c).card : ℝ)) := by
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro b _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro c _
    ring
  have hdecomp : (t : ℝ) * ∑ b, ∑ c, X b c -
      D * r * t * (∑ b, ((Sb b).card : ℝ)) * (∑ c, ((Tc c).card : ℝ)) / (N * r) =
      t * ∑ b, ∑ c, (X b c - D * (Sb b).card * (Tc c).card / N) := by
    simp only [Finset.sum_sub_distrib]
    rw [hS]
    rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN; simp
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    field_simp
    try ring
  rw [hdecomp, abs_mul, abs_of_pos ht']
  have hsum : |∑ b, ∑ c, (X b c - D * (Sb b).card * (Tc c).card / N)| ≤
      ε * D * ((∑ b, Real.sqrt ((Sb b).card)) * (∑ c, Real.sqrt ((Tc c).card))) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum; intro b _
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro c _
    refine (hEML b c).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (Nat.cast_nonneg _)]
  have hcs1 := sqrt_sum_le r (fun b => ((Sb b).card : ℝ)) (fun _ => Nat.cast_nonneg _)
  have hcs2 := sqrt_sum_le r (fun c => ((Tc c).card : ℝ)) (fun _ => Nat.cast_nonneg _)
  have hprod : (∑ b, Real.sqrt ((Sb b).card)) * (∑ c, Real.sqrt ((Tc c).card)) ≤
      r * Real.sqrt ((∑ b, ((Sb b).card : ℝ)) * (∑ c, ((Tc c).card : ℝ))) := by
    calc _ ≤ Real.sqrt (r * ∑ b, ((Sb b).card : ℝ)) * Real.sqrt (r * ∑ c, ((Tc c).card : ℝ)) :=
          mul_le_mul hcs1 hcs2 (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
            (Real.sqrt_nonneg _)
      _ = r * Real.sqrt ((∑ b, ((Sb b).card : ℝ)) * (∑ c, ((Tc c).card : ℝ))) :=
        sqrt_rr _ _ _ hr'.le (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
          (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
  calc (t : ℝ) * |∑ b, ∑ c, (X b c - D * (Sb b).card * (Tc c).card / N)|
      ≤ t * (ε * D * ((∑ b, Real.sqrt ((Sb b).card)) * (∑ c, Real.sqrt ((Tc c).card)))) :=
        mul_le_mul_of_nonneg_left hsum ht'.le
    _ ≤ t * (ε * D * (r * Real.sqrt ((∑ b, ((Sb b).card : ℝ)) * (∑ c, ((Tc c).card : ℝ))))) := by
        apply mul_le_mul_of_nonneg_left _ ht'.le
        exact mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = _ := by ring

theorem MixingT.mono {V P : Type} [Fintype V] [Fintype P] [DecidableEq V] {nbr : V → P → V}
    {ε ε' : ℝ} (h : MixingT nbr ε) (hε : ε ≤ ε') : MixingT nbr ε' := by
  intro S T
  refine (h S T).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  exact mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg _)

theorem mgg_gap_le : 5 * Real.sqrt 2 / 8 ≤ (89 / 100 : ℝ) := by
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]

theorem eight_pow (p : ℕ) : 8 ^ (2 ^ p) = 2 ^ (3 * 2 ^ p) := by
  rw [pow_mul]; norm_num

theorem iterSquareDeg_eight (p : ℕ) : iterSquareDeg 8 p = 8 ^ (2 ^ p) := by
  have := iterSquareDeg_pow2 3 p
  rw [eight_pow]; simpa using this

theorem expander_family_main (p j : ℕ) :
    ∃ G : BipGraph (2 ^ j) (2 * 8 ^ (2 ^ p)), G.Mixing ((89 / 100 : ℝ) ^ (2 ^ p)) := by
  have hε0 : (0 : ℝ) ≤ (89 / 100 : ℝ) ^ (2 ^ p) := by positivity
  by_cases hj : j ≤ 4
  · -- complete bipartite multigraph
    have hdvd : 2 ^ j ∣ 2 * 8 ^ (2 ^ p) := by
      rw [eight_pow, ← pow_succ']
      apply Nat.pow_dvd_pow
      have : 1 ≤ 2 ^ p := Nat.one_le_two_pow
      omega
    obtain ⟨q, hq⟩ := hdvd
    have hN : 0 < 2 ^ j := Nat.two_pow_pos j
    refine bip_of_typed (Equiv.refl _) (finProdFinEquiv.trans (finCongr hq.symm))
      (fun (_ : Fin (2 ^ j)) (x : Fin (2 ^ j) × Fin q) => x.1) ?_
      ((complete_mixing (2 ^ j) q hN).mono hε0)
    intro v
    rw [hq]
    have : (univ.filter fun x : Fin (2 ^ j) × (Fin (2 ^ j) × Fin q) => x.2.1 = v) =
        univ ×ˢ ({v} ×ˢ univ) := by ext ⟨u, a, b⟩; simp [eq_comm]
    rw [this]; simp [card_product]
  · push Not at hj
    set k := j / 2
    set m := 2 ^ k
    have hk : 2 ≤ k := by omega
    have hm : 3 ≤ m := by
      have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      simp only [m]; omega
    have hD : iterSquareDeg 8 p = 8 ^ (2 ^ p) := iterSquareDeg_eight p
    have hDpos : 0 < iterSquareDeg 8 p := by rw [hD]; positivity
    have hgap : spectralGap ((mgg m).iterSquare p) ≤ (89 / 100 : ℝ) ^ (2 ^ p) := by
      rw [spectralGap_iterSquare]
      exact pow_le_pow_left₀ (spectralGap_nonneg _) ((spectralGap_mgg m hm).trans mgg_gap_le) _
    have hmm : m * m = 2 ^ (2 * k) := by simp only [m]; rw [← pow_add]; ring_nf
    rcases Nat.even_or_odd j with ⟨k', hk'⟩ | ⟨k', hk'⟩
    · -- even: r = 1, t = 2
      have hjk : j = 2 * k := by omega
      have hV : Fintype.card (Fin (m * m) × Fin 1) = 2 ^ j := by simp [hmm, hjk]
      have hP : Fintype.card (Fin (iterSquareDeg 8 p) × Fin 1 × Fin 2) = 2 * 8 ^ (2 ^ p) := by
        simp [hD]; ring
      refine bip_of_typed (Fintype.equivFinOfCardEq hV) (Fintype.equivFinOfCardEq hP)
        (blowNbr ((mgg m).iterSquare p) 1 2) ?_ (blow_mixing ((mgg m).iterSquare p) 1 2 hDpos hgap)
      intro v; rw [blow_regular, hD]; ring
    · -- odd: r = 2, t = 1
      have hjk : j = 2 * k + 1 := by omega
      have hV : Fintype.card (Fin (m * m) × Fin 2) = 2 ^ j := by
        simp [hmm, hjk, pow_succ]
      have hP : Fintype.card (Fin (iterSquareDeg 8 p) × Fin 2 × Fin 1) = 2 * 8 ^ (2 ^ p) := by
        simp [hD]; ring
      refine bip_of_typed (Fintype.equivFinOfCardEq hV) (Fintype.equivFinOfCardEq hP)
        (blowNbr ((mgg m).iterSquare p) 2 1) ?_ (blow_mixing ((mgg m).iterSquare p) 2 1 hDpos hgap)
      intro v; rw [blow_regular, hD]; ring

end OptCompactLib
open OblivCircuit OptCompact

theorem solution (p j : ℕ) :
    ∃ G : BipGraph (2 ^ j) (2 * 8 ^ (2 ^ p)), G.Mixing ((89 / 100 : ℝ) ^ (2 ^ p)) :=
  OptCompactLib.expander_family_main p j
