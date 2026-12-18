-- Prove2me | solution 1 for DCPSim.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:05:14.750268+00:00
-- url     : https://prove2.me/submissions/c09e0c89-4d60-4317-bdc1-591357927ff2

import Mathlib
import Definitions.hex_be.hex_a0.Def_DCPSim_Basic
import Definitions.hex_5a.hex_d8.Def_DCPSim_Groups
import Definitions.hex_ab.hex_c4.Def_DCPSim_Stab
import Theorems.hex_57.hex_4a.Thm_DCPSim_proposition_2
import Theorems.hex_33.hex_0e.Thm_DCPSim_proposition_D_1

open DCPSim

namespace P2M_lemma2

lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a
  decide

lemma add_self_bits {n : ℕ} (z : Bits n) : z + z = 0 := by
  funext i
  have h : ∀ t : ZMod 2, t + t = 0 := by decide
  simpa using h (z i)

lemma Xs_mulVec {n : ℕ} (m : Bits n) (ψ : Bits n → ℂ) (y : Bits n) :
    (Xs m).mulVec ψ y = ψ (y + m) := by
  unfold Xs
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [Finset.sum_eq_single (y + m)]
  · have h : y = y + m + m := by rw [add_assoc, add_self_bits, add_zero]
    rw [if_pos h, one_mul]
  · intro x _ hx
    have h : ¬ y = x + m := by
      intro h
      apply hx
      rw [h, add_assoc, add_self_bits, add_zero]
    rw [if_neg h, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma omega8_prim : IsPrimitiveRoot ω8 8 := by
  have h := Complex.isPrimitiveRoot_exp 8 (by norm_num)
  have e : ω8 = Complex.exp (2 * Real.pi * Complex.I / (8 : ℕ)) := by
    unfold ω8
    congr 1
    push_cast
    ring
  rw [e]
  exact h

lemma norm_ω8 : ‖ω8‖ = 1 := by
  unfold ω8
  have : (Real.pi / 4 * Complex.I : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

lemma norm_w8 (a : ZMod 8) : ‖w8 a‖ = 1 := by
  unfold w8
  rw [norm_pow, norm_ω8, one_pow]

/-- `π(U)` is the `X` part of a normal form of the DCP operator `U`. -/
lemma piX_spec {n : ℕ} (U : Mat n) (hU : IsDCP U) :
    ∃ (k : ZMod 8) (s : Fin n → ZMod 4) (M : Matrix (Fin n) (Fin n) (ZMod 2)),
      IsSymZD M ∧ U = nfOp k s M (piX U) := by
  obtain ⟨p, hp, _⟩ := proposition_2 U hU
  have hex : ∃ x : Bits n, ∃ (k : ZMod 8) (s : Fin n → ZMod 4)
      (M : Matrix (Fin n) (Fin n) (ZMod 2)), IsSymZD M ∧ U = nfOp k s M x :=
    ⟨p.2.2.2, p.1, p.2.1, p.2.2.1, hp.1, hp.2⟩
  exact Classical.epsilon_spec hex

lemma piX_eq {n : ℕ} (U : Mat n) (hU : IsDCP U) (k : ZMod 8) (s : Fin n → ZMod 4)
    (M : Matrix (Fin n) (Fin n) (ZMod 2)) (x : Bits n) (hM : IsSymZD M)
    (h : U = nfOp k s M x) : piX U = x := by
  obtain ⟨k', s', M', hM', h'⟩ := piX_spec U hU
  obtain ⟨p, _, huniq⟩ := proposition_2 U hU
  have e1 := huniq (k', s', M', piX U) ⟨hM', h'⟩
  have e2 := huniq (k, s, M, x) ⟨hM, h⟩
  exact congrArg (fun p : ZMod 8 × (Fin n → ZMod 4) × Matrix (Fin n) (Fin n) (ZMod 2) × Bits n =>
    p.2.2.2) (e1.trans e2.symm)

lemma isSymZD_add {n : ℕ} {M₁ M₂ : Matrix (Fin n) (Fin n) (ZMod 2)} (h₁ : IsSymZD M₁)
    (h₂ : IsSymZD M₂) : IsSymZD (M₁ + M₂) :=
  ⟨h₁.1.add h₂.1, fun i => by rw [Matrix.add_apply, h₁.2 i, h₂.2 i, add_zero]⟩

/-- `π` is additive on DCP operators (Proposition D.1). -/
lemma piX_mul {n : ℕ} (U V : Mat n) (hU : IsDCP U) (hV : IsDCP V) (hUV : IsDCP (U * V)) :
    piX (U * V) = piX U + piX V := by
  obtain ⟨k₁, s₁, M₁, hM₁, h₁⟩ := piX_spec U hU
  obtain ⟨k₂, s₂, M₂, hM₂, h₂⟩ := piX_spec V hV
  have hprod := ((proposition_D_1 (n := n)).2 k₁ k₂ s₁ s₂ M₁ M₂ (piX U) (piX V) hM₁ hM₂).1
  have e : U * V = nfOp (k₁ + k₂ + 2 * ((phiSM s₂ M₂ (piX U)).val : ZMod 8))
      (fun i => s₁ i + s₂ i * (1 - 2 * bitCast ((piX U) i)) + 2 * bitCast ((M₂.mulVec (piX U)) i))
      (M₁ + M₂) (piX U + piX V) := by
    conv_lhs => rw [h₁, h₂]
    exact hprod
  exact piX_eq (U * V) hUV _ _ _ _ (isSymZD_add hM₁ hM₂) e

lemma Dsm_mulVec {n : ℕ} (s : Fin n → ZMod 4) (M : Matrix (Fin n) (Fin n) (ZMod 2))
    (hM : IsSymZD M) (φ : Bits n → ℂ) (y : Bits n) :
    (Dsm s M).mulVec φ y = Complex.I ^ (phiSM s M y).val * φ y := by
  have hD := (proposition_D_1 (n := n)).1 s M hM
  have hentry : ∀ v, Dsm s M y v = if y = v then Complex.I ^ (phiSM s M v).val else 0 := by
    intro v
    have h1 := congrFun (hD v) y
    simp only [ket, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, Pi.smul_apply, smul_eq_mul] at h1
    exact h1
  simp only [Matrix.mulVec, dotProduct, hentry, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]

/-- The action of a normal form on a vector. -/
lemma nfOp_mulVec {n : ℕ} (k : ZMod 8) (s : Fin n → ZMod 4) (M : Matrix (Fin n) (Fin n) (ZMod 2))
    (hM : IsSymZD M) (x : Bits n) (ψ : Bits n → ℂ) (y : Bits n) :
    (nfOp k s M x).mulVec ψ y = w8 k * (Complex.I ^ (phiSM s M y).val * ψ (y + x)) := by
  unfold nfOp
  rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, Pi.smul_apply, smul_eq_mul, Dsm_mulVec s M hM,
    Xs_mulVec]

end P2M_lemma2

open P2M_lemma2

open Classical in
/-- arXiv:2610.06811v1, Lemma 2, p. 11. Let `G ≤ D_n` and `ψ ∈ Fix(G)`. Then `supp ψ` is a
(disjoint) union of cosets of `X(G)` and the amplitudes have equal magnitude within each coset.
Equivalently, if `ψ ≠ 0`, `ψ = ∑_{j=1}^k a_j ∑_{v ∈ X(G)} b_{j,v}|x_j + v⟩` (4.40) for some `k ≥ 1`,
`a_j ∈ ℂ ∖ {0}`, representatives `x_j` of distinct cosets and `|b_{j,v}| = 1`. -/
theorem solution {n : ℕ} (G : Subgroup (Mat n)ˣ) (hG : G ≤ DCPGroup n) (ψ : Bits n → ℂ)
    (hψ : ψ ∈ FixG G) :
    (∀ x ∈ supp ψ, ∀ v ∈ XG G, x + v ∈ supp ψ ∧ ‖ψ (x + v)‖ = ‖ψ x‖) ∧
    (ψ ≠ 0 → ∃ (k : ℕ) (a : Fin k → ℂ) (xs : Fin k → Bits n) (b : Fin k → Bits n → ℂ),
      1 ≤ k ∧ (∀ j, a j ≠ 0) ∧ (∀ j j', j ≠ j' → xs j - xs j' ∉ XG G) ∧
      (∀ j v, ‖b j v‖ = 1) ∧
      ψ = ∑ j, a j • ∑ v ∈ Finset.univ.filter (· ∈ XG G), b j v • ket (xs j + v)) := by
  have hdcp : ∀ g ∈ G, IsDCP (g : Mat n) := fun g hg => ⟨g, hG hg, rfl⟩
  -- `π(1) = 0`
  have hpi1 : piX ((1 : (Mat n)ˣ) : Mat n) = 0 := by
    have h := piX_mul ((1 : (Mat n)ˣ) : Mat n) ((1 : (Mat n)ˣ) : Mat n) (hdcp 1 G.one_mem)
      (hdcp 1 G.one_mem) (by rw [← Units.val_mul]; exact hdcp _ (G.mul_mem G.one_mem G.one_mem))
    rw [← Units.val_mul, mul_one] at h
    have h2 : piX ((1 : (Mat n)ˣ) : Mat n) + piX ((1 : (Mat n)ˣ) : Mat n) =
        piX ((1 : (Mat n)ˣ) : Mat n) + 0 := by
      rw [add_zero]; exact h.symm
    exact (add_left_cancel h2)
  -- every element of `X(G)` is `π(g)` for some `g ∈ G`
  have hlift : ∀ v ∈ XG G, ∃ g ∈ G, piX (g : Mat n) = v := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
        obtain ⟨g, hg, rfl⟩ := hx
        exact ⟨g, hg, rfl⟩
    | zero => exact ⟨1, G.one_mem, hpi1⟩
    | add x y _ _ hx hy =>
        obtain ⟨g, hg, rfl⟩ := hx
        obtain ⟨h, hh, rfl⟩ := hy
        refine ⟨g * h, G.mul_mem hg hh, ?_⟩
        rw [Units.val_mul]
        exact piX_mul _ _ (hdcp g hg) (hdcp h hh)
          (by rw [← Units.val_mul]; exact hdcp _ (G.mul_mem hg hh))
    | smul a x _ hx =>
        obtain ⟨g, hg, rfl⟩ := hx
        rcases zmod2_cases a with rfl | rfl
        · exact ⟨1, G.one_mem, by rw [zero_smul]; exact hpi1⟩
        · exact ⟨g, hg, by rw [one_smul]⟩
  -- invariance of the moduli under translations by `X(G)`
  have hinv : ∀ v ∈ XG G, ∀ y, ‖ψ (y + v)‖ = ‖ψ y‖ := by
    intro v hv y
    obtain ⟨g, hg, hgv⟩ := hlift v hv
    obtain ⟨k, s, M, hM, hgform⟩ := piX_spec (g : Mat n) (hdcp g hg)
    have hfix : (g : Mat n).mulVec ψ = ψ := hψ _ ⟨g, hg, rfl⟩
    have h1 := congrFun hfix y
    rw [hgform, nfOp_mulVec k s M hM, hgv] at h1
    rw [← h1, norm_mul, norm_mul, norm_w8, norm_pow, Complex.norm_I, one_pow, one_mul, one_mul]
  have hpart1 : ∀ x ∈ supp ψ, ∀ v ∈ XG G, x + v ∈ supp ψ ∧ ‖ψ (x + v)‖ = ‖ψ x‖ := by
    intro x hx v hv
    have h := hinv v hv x
    refine ⟨?_, h⟩
    intro h0
    apply hx
    rw [← norm_eq_zero, ← h, norm_eq_zero]
    exact h0
  refine ⟨hpart1, ?_⟩
  intro hψ0
  -- the cosets of `X(G)` meeting the support
  set W : Submodule (ZMod 2) (Bits n) := XG G with hW
  set Sψ : Finset (Bits n) := Finset.univ.filter (fun x => ψ x ≠ 0) with hSψ
  set R : Finset (Bits n ⧸ W) := Sψ.image (Submodule.Quotient.mk (p := W)) with hR
  have hmemR : ∀ c : R, ∃ x ∈ Sψ, Submodule.Quotient.mk (p := W) x = (c : Bits n ⧸ W) :=
    fun c => Finset.mem_image.mp c.2
  set e : Fin R.card → R := fun j => R.equivFin.symm j with he
  have he_inj : Function.Injective e := R.equivFin.symm.injective
  set xs : Fin R.card → Bits n := fun j => Classical.choose (hmemR (e j)) with hxs
  have hxs_mem : ∀ j, xs j ∈ Sψ := fun j => (Classical.choose_spec (hmemR (e j))).1
  have hxs_mk : ∀ j, Submodule.Quotient.mk (p := W) (xs j) = (e j : Bits n ⧸ W) :=
    fun j => (Classical.choose_spec (hmemR (e j))).2
  have hxs_ne : ∀ j, ψ (xs j) ≠ 0 := fun j => (Finset.mem_filter.mp (hxs_mem j)).2
  refine ⟨R.card, fun j => ψ (xs j), xs,
    fun j v => if v ∈ W then ψ (xs j + v) / ψ (xs j) else 1, ?_, ?_, ?_, ?_, ?_⟩
  · -- `k ≥ 1`
    obtain ⟨y, hy⟩ : ∃ y, ψ y ≠ 0 := by
      by_contra h
      push Not at h
      exact hψ0 (funext h)
    have hyS : y ∈ Sψ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩
    exact Finset.card_pos.mpr ⟨_, Finset.mem_image_of_mem _ hyS⟩
  · -- `a_j ≠ 0`
    exact hxs_ne
  · -- distinct cosets
    intro j j' hjj' hmem
    apply hjj'
    apply he_inj
    apply Subtype.ext
    rw [← hxs_mk j, ← hxs_mk j']
    exact (Submodule.Quotient.eq W).mpr hmem
  · -- unimodular coefficients
    intro j v
    dsimp only
    split_ifs with hv
    · rw [norm_div, hinv v hv, div_self (norm_ne_zero_iff.mpr (hxs_ne j))]
    · exact norm_one
  · -- the expansion (4.40)
    have hvec : ∀ j, ψ (xs j) • ∑ v ∈ Finset.univ.filter (· ∈ XG G),
        (if v ∈ W then ψ (xs j + v) / ψ (xs j) else 1) • ket (xs j + v) =
        fun y => if y - xs j ∈ W then ψ y else 0 := by
      intro j
      funext y
      simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, ket, Pi.single_apply]
      by_cases hyj : y - xs j ∈ W
      · rw [if_pos hyj, Finset.mul_sum, Finset.sum_eq_single (y - xs j)]
        · rw [if_pos hyj, if_pos (show y = xs j + (y - xs j) by abel), mul_one,
            show xs j + (y - xs j) = y by abel]
          field_simp [hxs_ne j]
        · intro v _ hvne
          have hne : ¬ y = xs j + v := by
            intro hyv
            apply hvne
            rw [hyv]
            abel
          rw [if_neg hne, mul_zero, mul_zero]
        · intro h
          exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyj⟩) h
      · rw [if_neg hyj, Finset.mul_sum]
        apply Finset.sum_eq_zero
        intro v hv
        have hvW : v ∈ W := (Finset.mem_filter.mp hv).2
        have hne : ¬ y = xs j + v := by
          intro hyv
          apply hyj
          rw [hyv, add_sub_cancel_left]
          exact hvW
        rw [if_neg hne, mul_zero, mul_zero]
    show ψ = ∑ j, ψ (xs j) • ∑ v ∈ Finset.univ.filter (· ∈ XG G),
        (if v ∈ W then ψ (xs j + v) / ψ (xs j) else 1) • ket (xs j + v)
    simp only [hvec]
    funext y
    rw [Finset.sum_apply]
    show ψ y = ∑ j, if y - xs j ∈ W then ψ y else 0
    by_cases hy : ψ y = 0
    · rw [hy]
      simp
    · -- exactly one coset representative is congruent to `y`
      have hyS : y ∈ Sψ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩
      have hyR : Submodule.Quotient.mk (p := W) y ∈ R := Finset.mem_image_of_mem _ hyS
      set j₀ : Fin R.card := R.equivFin ⟨_, hyR⟩ with hj₀
      have hej₀ : (e j₀ : Bits n ⧸ W) = Submodule.Quotient.mk (p := W) y := by
        rw [he, hj₀]
        simp
      rw [Finset.sum_eq_single j₀]
      · rw [if_pos]
        rw [← Submodule.Quotient.eq W, hxs_mk j₀, hej₀]
      · intro j _ hj
        rw [if_neg]
        intro hmem
        apply hj
        apply he_inj
        apply Subtype.ext
        rw [hej₀, ← hxs_mk j]
        exact ((Submodule.Quotient.eq W).mpr hmem).symm
      · intro h
        exact absurd (Finset.mem_univ _) h
