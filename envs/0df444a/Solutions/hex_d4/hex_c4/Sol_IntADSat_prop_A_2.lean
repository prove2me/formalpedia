-- Prove2me | solution 1 for IntADSat.prop_A_2
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T13:00:15.191908+00:00
-- url     : https://prove2.me/submissions/7307e4fe-0c5c-4601-a637-f7fb239a366d

import Mathlib
import Definitions.hex_18.hex_a1.Def_IntADSat_wordLattice
import Definitions.hex_cf.hex_a3.Def_IntADSat_wordModule

set_option autoImplicit false

open IntADSat

namespace P2M_d4c42329

open UniformADProbes.Trace

lemma map_wordEval {R S : Type} [Ring R] [Ring S] (φ : R →+* S) (H K : R) (w : Word) :
    φ (wordEval H K w) = wordEval (φ H) (φ K) w := by
  unfold wordEval
  induction w.toList with
  | nil => simp
  | cons b l ih =>
    simp only [List.foldr_cons]
    rw [map_mul, ih]
    split_ifs <;> rfl

lemma wordVec_cast (R : Type) [CommRing R] {n : ℕ} (G : SimpleGraph (Fin n)) (w : Word) :
    (wordEval ((adjacency G).map (Int.cast : ℤ → R)) ((degreeMatrix G).map (Int.cast : ℤ → R)) w).mulVec
      (fun _ => 1) = fun i => ((wordVec G w i : ℤ) : R) := by
  have h := map_wordEval (Int.castRingHom R).mapMatrix (adjacency G) (degreeMatrix G) w
  simp only [RingHom.mapMatrix_apply] at h
  ext i
  have h2 := RingHom.map_mulVec (Int.castRingHom R) (wordEval (adjacency G) (degreeMatrix G) w)
    (fun _ => 1) i
  rw [h] at h2
  have e1 : (⇑(Int.castRingHom R) : ℤ → R) = Int.cast := rfl
  rw [e1] at h2
  simp only [Function.comp_def, Int.cast_one] at h2
  unfold wordVec
  exact h2.symm

lemma castVec_mem (R : Type) [CommRing R] {n : ℕ} (G : SimpleGraph (Fin n)) {y : Fin n → ℤ}
    (hy : y ∈ wordLattice G) : (fun i => ((y i : ℤ) : R)) ∈ wordModule R G := by
  unfold wordLattice at hy
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, rfl⟩ := hx
    apply Submodule.subset_span
    exact ⟨w, wordVec_cast R G w⟩
  | zero =>
    have : (fun i => (((0 : Fin n → ℤ) i : ℤ) : R)) = 0 := by ext i; simp
    rw [this]; exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    have : (fun i => (((x + y) i : ℤ) : R)) =
        (fun i => ((x i : ℤ) : R)) + (fun i => ((y i : ℤ) : R)) := by ext i; simp
    rw [this]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    have : (fun i => (((a • x) i : ℤ) : R)) = (a : R) • (fun i => ((x i : ℤ) : R)) := by
      ext i; simp
    rw [this]; exact Submodule.smul_mem _ _ hx

lemma top_of_single_mem {R : Type} [CommRing R] {n : ℕ} (W : Submodule R (Fin n → R))
    (h : ∀ j : Fin n, (Pi.single j 1 : Fin n → R) ∈ W) : W = ⊤ := by
  rw [eq_top_iff, ← (Pi.basisFun R (Fin n)).span_eq, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  simpa using h j

variable {n : ℕ} (G : SimpleGraph (Fin n)) (p : ℕ) [hp : Fact p.Prime]

lemma c1_to_c2 (h : wordModule (ZMod p) G = ⊤) :
    ∀ x : Fin n → ℤ, ∃ y ∈ wordLattice G, ∃ z : Fin n → ℤ, x = y + (p : ℤ) • z := by
  have key : ∀ v ∈ wordModule (ZMod p) G, ∃ y ∈ wordLattice G,
      (fun i => ((y i : ℤ) : ZMod p)) = v := by
    intro v hv
    unfold wordModule at hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨w, rfl⟩ := hx
      exact ⟨wordVec G w, Submodule.subset_span ⟨w, rfl⟩, (wordVec_cast _ G w).symm⟩
    | zero => exact ⟨0, Submodule.zero_mem _, by ext; simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      exact ⟨a + b, Submodule.add_mem _ ha hb, by ext; simp⟩
    | smul c x _ hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      refine ⟨(c.val : ℤ) • a, Submodule.smul_mem _ _ ha, ?_⟩
      ext i; simp
  intro x
  obtain ⟨y, hy, hxy⟩ := key (fun i => ((x i : ℤ) : ZMod p)) (h ▸ Submodule.mem_top)
  refine ⟨y, hy, fun i => (x i - y i) / p, ?_⟩
  ext i
  have hi : ((x i - y i : ℤ) : ZMod p) = 0 := by
    have := congrFun hxy i
    push_cast
    rw [sub_eq_zero]
    exact this.symm
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hi
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Int.mul_ediv_cancel' hi]; ring

lemma c2_to_c2' (h : ∀ x : Fin n → ℤ, ∃ y ∈ wordLattice G, ∃ z : Fin n → ℤ, x = y + (p : ℤ) • z) :
    ∃ d : ℤ, ¬ (p : ℤ) ∣ d ∧ ∀ x : Fin n → ℤ, d • x ∈ wordLattice G := by
  choose y hy z hz using fun j : Fin n => h (Pi.single j 1)
  let Y : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => y j i
  refine ⟨Y.det, ?_, ?_⟩
  · intro hdvd
    have h1 : ((Y.det : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hdvd
    have h2 : (Int.castRingHom (ZMod p)).mapMatrix Y = 1 := by
      ext i j
      have := congrFun (hz j) i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Y, Matrix.of_apply, eq_intCast]
      have h3 : (((Pi.single j (1 : ℤ) : Fin n → ℤ) i : ℤ) : ZMod p) =
          ((y j i + p * z j i : ℤ) : ZMod p) := by
        rw [← this]
      push_cast at h3
      rw [ZMod.natCast_self, zero_mul, add_zero] at h3
      rw [← h3, Matrix.one_apply, Pi.single_apply]
      split_ifs <;> simp
    have h3 := RingHom.map_det (Int.castRingHom (ZMod p)) Y
    rw [h2, Matrix.det_one] at h3
    simp only [eq_intCast] at h3
    rw [h3] at h1
    exact one_ne_zero h1
  · have hY : ∀ i k, Y i k = y k i := fun _ _ => rfl
    have hcol : ∀ j, Y.det • (Pi.single j 1 : Fin n → ℤ) ∈ wordLattice G := by
      intro j
      have : Y.det • (Pi.single j 1 : Fin n → ℤ) = ∑ k, (Y.adjugate k j) • y k := by
        ext i
        have h1 := congrFun (congrFun (Matrix.mul_adjugate Y) i) j
        rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] at h1
        rw [Pi.smul_apply, Pi.single_apply, Finset.sum_apply, ← h1]
        exact Finset.sum_congr rfl fun k _ => by simp only [Pi.smul_apply, smul_eq_mul, hY]; ring
      rw [this]
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hy k)
    intro x
    have : Y.det • x = ∑ j, x j • (Y.det • (Pi.single j 1 : Fin n → ℤ)) := by
      ext i
      simp [Finset.sum_apply, Pi.single_apply]
      ring
    rw [this]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hcol j)

lemma c2'_to_c2 (h : ∃ d : ℤ, ¬ (p : ℤ) ∣ d ∧ ∀ x : Fin n → ℤ, d • x ∈ wordLattice G) :
    ∀ x : Fin n → ℤ, ∃ y ∈ wordLattice G, ∃ z : Fin n → ℤ, x = y + (p : ℤ) • z := by
  obtain ⟨d, hd, hdx⟩ := h
  have hcop : IsCoprime (p : ℤ) d :=
    (Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hp.out)).2 hd
  obtain ⟨a, b, hab⟩ := hcop
  intro x
  refine ⟨b • (d • x), Submodule.smul_mem _ _ (hdx x), a • x, ?_⟩
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (-(x i)) * hab

lemma c2_to_c1 (h : ∀ x : Fin n → ℤ, ∃ y ∈ wordLattice G, ∃ z : Fin n → ℤ, x = y + (p : ℤ) • z) :
    wordModule (ZMod p) G = ⊤ := by
  rw [eq_top_iff]
  intro v _
  obtain ⟨y, hy, z, hxyz⟩ := h (fun i => ((v i).val : ℤ))
  have : v = fun i => ((y i : ℤ) : ZMod p) := by
    ext i
    have := congrFun hxyz i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    have h' : (((v i).val : ℤ) : ZMod p) = ((y i + p * z i : ℤ) : ZMod p) := by rw [← this]
    push_cast at h'
    rw [ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val] at h'
    exact h'
  rw [this]; exact castVec_mem _ G hy

lemma c2'_to_c3 (h : ∃ d : ℤ, ¬ (p : ℤ) ∣ d ∧ ∀ x : Fin n → ℤ, d • x ∈ wordLattice G) :
    Submodule.span ℤ_[p] ((fun x : Fin n → ℤ => fun i => ((x i : ℤ) : ℤ_[p])) ''
      (wordLattice G : Set (Fin n → ℤ))) = ⊤ := by
  obtain ⟨d, hd, hdx⟩ := h
  have hu : IsUnit (d : ℤ_[p]) := by
    rw [PadicInt.isUnit_iff]
    have h1 := PadicInt.norm_le_one (d : ℤ_[p])
    have h2 : ¬ ‖(d : ℤ_[p])‖ < 1 := by rw [PadicInt.norm_int_lt_one_iff_dvd]; exact hd
    exact le_antisymm h1 (not_lt.1 h2)
  apply top_of_single_mem
  intro j
  have hmem : (fun i => (((d • (Pi.single j 1 : Fin n → ℤ)) i : ℤ) : ℤ_[p])) ∈
      Submodule.span ℤ_[p] ((fun x : Fin n → ℤ => fun i => ((x i : ℤ) : ℤ_[p])) ''
        (wordLattice G : Set (Fin n → ℤ))) :=
    Submodule.subset_span ⟨_, hdx _, rfl⟩
  have : (fun i => (((d • (Pi.single j 1 : Fin n → ℤ)) i : ℤ) : ℤ_[p])) =
      (d : ℤ_[p]) • (Pi.single j 1 : Fin n → ℤ_[p]) := by
    ext i
    simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    split_ifs <;> simp
  rw [this] at hmem
  obtain ⟨u, hu⟩ := hu
  have := Submodule.smul_mem _ (↑u⁻¹ : ℤ_[p]) hmem
  rwa [← hu, smul_smul, Units.inv_mul, one_smul] at this

lemma c3_to_c1 (h : Submodule.span ℤ_[p] ((fun x : Fin n → ℤ => fun i => ((x i : ℤ) : ℤ_[p])) ''
      (wordLattice G : Set (Fin n → ℤ))) = ⊤) :
    wordModule (ZMod p) G = ⊤ := by
  have key : ∀ v ∈ Submodule.span ℤ_[p] ((fun x : Fin n → ℤ => fun i => ((x i : ℤ) : ℤ_[p])) ''
      (wordLattice G : Set (Fin n → ℤ))),
      (fun i => PadicInt.toZMod (v i)) ∈ wordModule (ZMod p) G := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y, hy, rfl⟩ := hx
      have : (fun i => PadicInt.toZMod (((y i : ℤ) : ℤ_[p]))) = fun i => ((y i : ℤ) : ZMod p) := by
        ext i; simp [map_intCast]
      rw [this]; exact castVec_mem _ G hy
    | zero =>
      have : (fun i => PadicInt.toZMod ((0 : Fin n → ℤ_[p]) i)) = 0 := by ext i; simp
      rw [this]; exact Submodule.zero_mem _
    | add x y _ _ hx hy =>
      have : (fun i => PadicInt.toZMod ((x + y) i)) =
          (fun i => PadicInt.toZMod (x i)) + (fun i => PadicInt.toZMod (y i)) := by ext i; simp
      rw [this]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx =>
      have : (fun i => PadicInt.toZMod ((c • x) i)) =
          PadicInt.toZMod c • (fun i => PadicInt.toZMod (x i)) := by ext i; simp
      rw [this]; exact Submodule.smul_mem _ _ hx
  rw [eq_top_iff]
  intro u _
  have : u = fun i => PadicInt.toZMod (((u i).val : ℕ) : ℤ_[p]) := by
    ext i; simp
  rw [this]
  apply key
  rw [h]; exact Submodule.mem_top

lemma c2'_to_c4 (h : ∃ d : ℤ, ¬ (p : ℤ) ∣ d ∧ ∀ x : Fin n → ℤ, d • x ∈ wordLattice G) :
    Module.finrank ℚ (wordModule ℚ G) = n ∧ ¬ p ∣ Nat.card ((Fin n → ℤ) ⧸ wordLattice G) := by
  obtain ⟨d, hd, hdx⟩ := h
  have hd0 : d ≠ 0 := by rintro rfl; exact hd (dvd_zero _)
  constructor
  · have htop : wordModule ℚ G = ⊤ := by
      apply top_of_single_mem
      intro j
      have hmem := castVec_mem ℚ G (hdx (Pi.single j 1))
      have : (fun i => (((d • (Pi.single j 1 : Fin n → ℤ)) i : ℤ) : ℚ)) =
          (d : ℚ) • (Pi.single j 1 : Fin n → ℚ) := by
        ext i
        simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul]
        split_ifs <;> simp
      rw [this] at hmem
      have := Submodule.smul_mem _ ((d : ℚ)⁻¹) hmem
      rwa [smul_smul, inv_mul_cancel₀ (by exact_mod_cast hd0), one_smul] at this
    rw [htop, finrank_top, Module.finrank_fin_fun]
  · have hann : ∀ q : (Fin n → ℤ) ⧸ wordLattice G, d • q = 0 := by
      intro q
      induction q using Submodule.Quotient.induction_on with
      | H x => rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]; exact hdx x
    have hfin : Finite ((Fin n → ℤ) ⧸ wordLattice G) := by
      apply Module.finite_of_fg_torsion
      intro q
      exact ⟨⟨d, mem_nonZeroDivisors_of_ne_zero hd0⟩, hann q⟩
    intro hpQ
    obtain ⟨q, hq⟩ := exists_prime_addOrderOf_dvd_card' p hpQ
    have : (addOrderOf q : ℤ) ∣ d := addOrderOf_dvd_iff_zsmul_eq_zero.2 (hann q)
    rw [hq] at this
    exact hd this

omit hp in
lemma c4_to_c2' (h : ¬ p ∣ Nat.card ((Fin n → ℤ) ⧸ wordLattice G)) :
    ∃ d : ℤ, ¬ (p : ℤ) ∣ d ∧ ∀ x : Fin n → ℤ, d • x ∈ wordLattice G := by
  refine ⟨(Nat.card ((Fin n → ℤ) ⧸ wordLattice G) : ℤ), ?_, ?_⟩
  · exact_mod_cast h
  · intro x
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_smul, natCast_zsmul]
    exact card_nsmul_eq_zero'

end P2M_d4c42329

open P2M_d4c42329 in
theorem solution {n : ℕ} (G : SimpleGraph (Fin n)) (p : ℕ) [Fact p.Prime] :
    List.TFAE
      [wordModule (ZMod p) G = ⊤,
       ∀ x : Fin n → ℤ, ∃ y ∈ wordLattice G, ∃ z : Fin n → ℤ, x = y + (p : ℤ) • z,
       Submodule.span ℤ_[p] ((fun x : Fin n → ℤ => fun i => ((x i : ℤ) : ℤ_[p])) '' (wordLattice G : Set (Fin n → ℤ))) = ⊤,
       Module.finrank ℚ (wordModule ℚ G) = n ∧ ¬ p ∣ Nat.card ((Fin n → ℤ) ⧸ wordLattice G)] ∧
    (wordLattice G = ⊤ ↔ ∀ q : ℕ, q.Prime → wordModule (ZMod q) G = ⊤) := by
  refine ⟨?_, ?_⟩
  · tfae_have 1 → 2 := c1_to_c2 G p
    tfae_have 2 → 4 := fun h => c2'_to_c4 G p (c2_to_c2' G p h)
    tfae_have 4 → 2 := fun h => c2'_to_c2 G p (c4_to_c2' G p h.2)
    tfae_have 2 → 3 := fun h => c2'_to_c3 G p (c2_to_c2' G p h)
    tfae_have 3 → 1 := c3_to_c1 G p
    tfae_finish
  · constructor
    · intro hΛ q hq
      have := Fact.mk hq
      apply c2_to_c1 G q
      intro x
      exact ⟨x, hΛ ▸ Submodule.mem_top, 0, by simp⟩
    · intro h
      have hcard : Nat.card ((Fin n → ℤ) ⧸ wordLattice G) = 1 := by
        rw [Nat.eq_one_iff_not_exists_prime_dvd]
        intro q hq
        have := Fact.mk hq
        exact (c2'_to_c4 G q (c2_to_c2' G q (c1_to_c2 G q (h q hq)))).2
      rw [Nat.card_eq_one_iff_unique] at hcard
      exact Submodule.Quotient.subsingleton_iff.1 hcard.1
