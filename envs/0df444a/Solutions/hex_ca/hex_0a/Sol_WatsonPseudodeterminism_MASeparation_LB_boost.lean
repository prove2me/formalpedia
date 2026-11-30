-- Prove2me | solution 1 for WatsonPseudodeterminism.MASeparation.LB.boost
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:29:21.623497+00:00
-- url     : https://prove2.me/submissions/86da09da-9e29-429f-a3aa-42913af9cdaa

import Theorems.hex_3b.hex_8e.Thm_WatsonPseudodeterminism_MASeparation_LB_decompose
import Theorems.hex_eb.hex_c6.Thm_WatsonPseudodeterminism_MASeparation_LB_card_slice_struct_pos

open WatsonPseudodeterminism.MASeparation WatsonPseudodeterminism.MASeparation.LB

namespace BoostAux

lemma width_eq {h m : ℕ} (s : GadgetStructure h m) :
    s.width = (Finset.univ.filter (fun i => s.c i ≠ none)).card := by
  unfold GadgetStructure.width; convert rfl

lemma slice_disj {h m : ℕ} (Q : GadgetRectangle h m) {z1 z2 : Fin m → Bool} (hne : z1 ≠ z2) :
    Disjoint (slice Q z1) (slice Q z2) := by
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  unfold slice at hp1 hp2
  rw [Finset.mem_filter] at hp1 hp2
  exact hne (hp1.2.symm.trans hp2.2)

lemma flip_inj {m : ℕ} (z : Fin m → Bool) {i j : Fin m} (hij : flipSet z {i} = flipSet z {j}) :
    i = j := by
  by_contra hne
  have := congrFun hij i
  simp [flipSet, hne] at this

lemma card_multiSlice_flipJ {h n : ℕ} (Q : GadgetRectangle h n) (z : Fin n → Bool)
    (s : GadgetStructure h n) :
    (multiSlice Q (flipJ z s)).card = ∑ j ∈ rightFree s, (slice Q (flipSet z {j})).card := by
  classical
  have : multiSlice Q (flipJ z s) = (rightFree s).biUnion (fun j => slice Q (flipSet z {j})) := by
    ext p
    simp only [multiSlice, flipJ, slice, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨hp, j, hj, hfj⟩; exact ⟨j, hj, hp, hfj.symm⟩
    · rintro ⟨j, hj, hp, hfj⟩; exact ⟨hp, j, hj, hfj.symm⟩
  rw [this, Finset.card_biUnion]
  intro i _ j _ hij
  exact slice_disj Q (fun h => hij (flip_inj z h))

lemma flip_agrees {h m : ℕ} (s : GadgetStructure h m) (z : Fin m → Bool) (hz : s.Agrees z)
    (j : Fin m) (hj : s.c j = none) : s.Agrees (flipSet z {j}) := by
  intro i b hib
  have hij : i ≠ j := by
    rintro rfl; rw [hj] at hib; exact absurd hib (by simp)
  simp [flipSet, hij, hz i b hib]

lemma bal_ratio {h m : ℕ} (Q : GadgetRectangle h m) (s : GadgetStructure h m)
    (hQ : StructureBalanced Q s) (z1 z2 : Fin m → Bool) (h1 : s.Agrees z1) (h2 : s.Agrees z2) :
    ((slice Q z1).card : ℝ) ≤ 1.0201 * (slice Q z2).card := by
  obtain ⟨_, b1⟩ := hQ.2 z1 h1
  obtain ⟨a2, _⟩ := hQ.2 z2 h2
  have := (div_le_iff₀ (by norm_num : (0:ℝ) < 1.01)).1 a2
  nlinarith

lemma sum_multiSlice_le {h m : ℕ} (R : GadgetRectangle h m) (qs : Finset (GadgetRectangle h m))
    (Z : Finset (Fin m → Bool)) (g : BlockInput h m → BlockInput h m → Bool) (b : Bool)
    (hsub : ∀ Q ∈ qs, Subrectangle Q R) (hb : ∀ Q ∈ qs, ∀ p ∈ rectPoints Q, g p.1 p.2 = b)
    (hdis : ∀ Q ∈ qs, ∀ Q' ∈ qs, Q ≠ Q' → DisjointRectangles Q Q') :
    ∑ Q ∈ qs, ((multiSlice Q Z).card : ℝ) ≤
      (((multiSlice R Z).filter (fun p => g p.1 p.2 = b)).card : ℝ) := by
  classical
  rw [← Nat.cast_sum, ← Finset.card_biUnion]
  · exact_mod_cast Finset.card_le_card (by
      intro p hp
      simp only [Finset.mem_biUnion] at hp
      obtain ⟨Q, hQ, hp⟩ := hp
      simp only [multiSlice, Finset.mem_filter] at hp ⊢
      exact ⟨⟨hsub Q hQ hp.1, hp.2⟩, hb Q hQ p hp.1⟩)
  · intro Q hQ Q' hQ' hne
    exact Finset.disjoint_filter_filter (hdis Q hQ Q' hQ' hne)

/-- Number of free right coordinates of `s` that are still free in an extension `s'`. -/
lemma card_free_ext {h n : ℕ} (s s' : GadgetStructure h n) (hext : Extends s s') :
    ((rightFree s).card : ℝ) - ((s'.width : ℝ) - s.width) ≤
      (((rightFree s).filter (fun j => s'.c j = none)).card : ℝ) := by
  classical
  have hsub : Finset.univ.filter (fun i => s.c i ≠ none) ⊆ Finset.univ.filter (fun i => s'.c i ≠ none) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rw [(hext i hi).2.2]; exact hi
  have hsd := Finset.card_sdiff_of_subset hsub
  have h1 : (rightFree s).filter (fun j => ¬ s'.c j = none) ⊆
      Finset.univ.filter (fun i => s'.c i ≠ none) \ Finset.univ.filter (fun i => s.c i ≠ none) := by
    intro j hj
    simp only [rightFree, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff] at hj ⊢
    exact ⟨hj.2, fun h => h hj.1.2⟩
  have h2 := Finset.card_le_card h1
  have h3 := Finset.card_filter_add_card_filter_not (s := rightFree s) (fun j => s'.c j = none)
  rw [width_eq s, width_eq s']
  have hle := Finset.card_le_card hsub
  have : (((rightFree s).filter (fun j => ¬ s'.c j = none)).card : ℝ) ≤
      ((Finset.univ.filter (fun i => s'.c i ≠ none)).card : ℝ) -
        ((Finset.univ.filter (fun i => s.c i ≠ none)).card : ℝ) := by
    rw [← Nat.cast_sub hle, ← hsd]; exact_mod_cast h2
  have h3' : (((rightFree s).filter (fun j => s'.c j = none)).card : ℝ) +
      (((rightFree s).filter (fun j => ¬ s'.c j = none)).card : ℝ) = ((rightFree s).card : ℝ) := by
    exact_mod_cast h3
  linarith

/-- `|rightFree s| ≥ n/2 - width`. -/
lemma card_rightFree {h n : ℕ} (s : GadgetStructure h n) :
    (n : ℝ) / 2 - s.width ≤ ((rightFree s).card : ℝ) := by
  classical
  have h1 : Finset.univ.filter (fun j : Fin n => n / 2 ≤ j.val) ⊆
      rightFree s ∪ Finset.univ.filter (fun i => s.c i ≠ none) := by
    intro j hj
    simp only [rightFree, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hj ⊢
    by_cases hc : s.c j = none
    · exact Or.inl ⟨hj, hc⟩
    · exact Or.inr hc
  have h2 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
  have h3 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (fun j : Fin n => j.val < n / 2)
  have h4 : (Finset.univ.filter (fun j : Fin n => j.val < n / 2)).card = n / 2 := by
    rw [Fin.card_filter_val_lt]; omega
  have h5 : (Finset.univ.filter (fun j : Fin n => ¬ j.val < n / 2)) =
      Finset.univ.filter (fun j : Fin n => n / 2 ≤ j.val) := by
    ext j; simp
  rw [h4, h5, Finset.card_univ, Fintype.card_fin] at h3
  rw [width_eq s]
  have h6 : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := Nat.cast_div_le
  have h7 : ((n : ℕ) : ℝ) = ((n / 2 : ℕ) : ℝ) +
      ((Finset.univ.filter (fun j : Fin n => n / 2 ≤ j.val)).card : ℝ) := by exact_mod_cast h3.symm
  have h8 : ((Finset.univ.filter (fun j : Fin n => n / 2 ≤ j.val)).card : ℝ) ≤
      ((rightFree s).card : ℝ) + ((Finset.univ.filter (fun i => s.c i ≠ none)).card : ℝ) := by
    exact_mod_cast h2
  linarith

lemma perQ {h n : ℕ} (s s' : GadgetStructure h n) (hext : Extends s s') (z : Fin n → Bool)
    (hz' : s'.Agrees z) (Q : GadgetRectangle h n) (hbalQ : StructureBalanced Q s') (a : ℝ)
    (ha : a = ((rightFree s).card : ℝ)) (hdw' : (s'.width : ℝ) - s.width ≤ 0.013 * a) :
    0.967 * a * ((slice Q z).card : ℝ) ≤ ((multiSlice Q (flipJ z s)).card : ℝ) := by
  have hfree := card_free_ext s s' hext
  have hc : 0.987 * a ≤ (((rightFree s).filter (fun j => s'.c j = none)).card : ℝ) := by
    rw [← ha] at hfree; linarith
  have hQz : (0:ℝ) ≤ (slice Q z).card := by positivity
  have hs1 : ∑ j ∈ (rightFree s).filter (fun j => s'.c j = none), ((slice Q z).card : ℝ) / 1.0201 ≤
      ∑ j ∈ (rightFree s).filter (fun j => s'.c j = none), ((slice Q (flipSet z {j})).card : ℝ) := by
    apply Finset.sum_le_sum
    intro j hj
    rw [Finset.mem_filter] at hj
    have := bal_ratio Q s' hbalQ z (flipSet z {j}) hz' (flip_agrees s' z hz' j hj.2)
    rw [div_le_iff₀ (by norm_num)]; linarith
  have hs2 : ∑ j ∈ (rightFree s).filter (fun j => s'.c j = none), ((slice Q (flipSet z {j})).card : ℝ) ≤
      ∑ j ∈ rightFree s, ((slice Q (flipSet z {j})).card : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
  have hs0 : 0.967 * a * ((slice Q z).card : ℝ) ≤
      ∑ j ∈ (rightFree s).filter (fun j => s'.c j = none), ((slice Q z).card : ℝ) / 1.0201 := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have := mul_le_mul_of_nonneg_right hc hQz
    rw [mul_div_assoc', le_div_iff₀ (by norm_num)]
    nlinarith
  have heq : ((multiSlice Q (flipJ z s)).card : ℝ) = ∑ j ∈ rightFree s, ((slice Q (flipSet z {j})).card : ℝ) := by
    rw [card_multiSlice_flipJ]; push_cast; rfl
  rw [heq]; linarith

lemma ratioJ {h n : ℕ} (s : GadgetStructure h n) (z : Fin n → Bool) (hz : s.Agrees z)
    (R : GadgetRectangle h n) (hbal : StructureBalanced R s) :
    ((multiSlice R (flipJ z s)).card : ℝ) ≤ 1.0201 * ((rightFree s).card : ℝ) * (slice R z).card := by
  have heq : ((multiSlice R (flipJ z s)).card : ℝ) = ∑ j ∈ rightFree s, ((slice R (flipSet z {j})).card : ℝ) := by
    rw [card_multiSlice_flipJ]; push_cast; rfl
  rw [heq]
  calc ∑ j ∈ rightFree s, ((slice R (flipSet z {j})).card : ℝ)
      ≤ ∑ j ∈ rightFree s, 1.0201 * ((slice R z).card : ℝ) := by
        apply Finset.sum_le_sum; intro j hj
        have hjc : s.c j = none := by
          classical
          simp only [rightFree, Finset.mem_filter] at hj; exact hj.2.2
        exact bal_ratio R s hbal _ _ (flip_agrees s z hz j hjc) hz
    _ = 1.0201 * ((rightFree s).card : ℝ) * (slice R z).card := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring

lemma final_arith (a X0 X1 Rz S M Y0 SJ : ℝ) (hapos : 0 < a) (hRz : 0 ≤ Rz) (hX : X0 + X1 = Rz)
    (hsum : 0.99 * (X0 - 1 / 16 * Rz) ≤ S) (hB : 0.967 * a * S ≤ SJ) (hC : SJ ≤ Y0)
    (hE : Y0 ≤ 0.32 * M) (hD : M ≤ 1.0201 * a * Rz) : 0.55 * Rz ≤ X1 := by
  have hmain : 0.967 * 0.99 * (X0 - 1 / 16 * Rz) ≤ 0.32 * 1.0201 * Rz := by
    by_contra hc
    push Not at hc
    have h1 := mul_lt_mul_of_pos_left hc hapos
    have h2 : 0.967 * a * (0.99 * (X0 - 1 / 16 * Rz)) ≤ 0.967 * a * S :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    nlinarith
  linarith

end BoostAux

theorem solution (r d : ℕ) (hr : 10 ^ 4 ≤ r) (hreven : Even r) (hd1 : 24 ≤ d) (hd2 : (d : ℝ) ≤ r / 100)
    (F' : BlockInput (gadgetLength (r * r)) (r * r) → BlockInput (gadgetLength (r * r)) (r * r) → Bool) (t : ℕ) (z : Fin (r * r) → Bool) (s : GadgetStructure (gadgetLength (r * r)) (r * r))
    (R : GadgetRectangle (gadgetLength (r * r)) (r * r)) (k : ℝ)
    (hinv : IterInv r d F' t z s R k)
    (P : Protocol (BlockInput (gadgetLength (r * r)) (r * r)) (BlockInput (gadgetLength (r * r)) (r * r))) (hP : P.depth ≤ d)
    (herr : (errCount P F' (multiSlice R (flipJ z s)) : ℝ) ≤
      0.02 * ((multiSlice R (flipJ z s)).card : ℝ)) :
    (0.55 : ℝ) * ((slice R z).card : ℝ) ≤
      (((slice R z).filter (fun p => P.eval p.1 p.2 = true)).card : ℝ) := by
  classical
  obtain ⟨_, hleftEq, hzs, hbal, hk, hF, hpot⟩ := hinv
  rcases Nat.eq_zero_or_pos (slice R z).card with hR0 | hRpos
  · rw [hR0]; simp
  have hr0 : (10000:ℝ) ≤ r := by exact_mod_cast hr
  have hN2 : 2 ^ 10 ≤ r * r := by nlinarith
  have hh : 1 ≤ gadgetLength (r * r) := by
    unfold gadgetLength
    have := Nat.clog_pos (b := 2) (n := r * r) (by norm_num) (by nlinarith)
    omega
  -- k ≥ 0
  have hSpos := card_slice_struct_pos _ _ hh s z hzs
  have hRle : (slice R z).card ≤ (slice s.rectangle z).card := by
    apply Finset.card_le_card
    intro p hp
    unfold slice at hp ⊢
    rw [Finset.mem_filter] at hp ⊢
    exact ⟨hbal.1 hp.1, hp.2⟩
  have hk0 : 0 ≤ k := by
    by_contra hneg
    push Not at hneg
    have h1 : (1:ℝ) < (2:ℝ) ^ (-k) := Real.one_lt_rpow (by norm_num) (by linarith)
    have hS : (0:ℝ) < (slice s.rectangle z).card := by exact_mod_cast hSpos
    have h2 : ((slice s.rectangle z).card : ℝ) < (2:ℝ) ^ (-k) * (slice s.rectangle z).card := by
      nlinarith
    have : ((slice R z).card : ℝ) ≤ (slice s.rectangle z).card := by exact_mod_cast hRle
    linarith
  -- t ≤ r/2
  have h2t : 2 * t ≤ r := by
    have h1 : r * t ≤ r * r / 2 := by omega
    have h2 : r * t * 2 ≤ r * r := (Nat.le_div_iff_mul_le (by norm_num)).1 h1
    have hrpos : 0 < r := by omega
    have h3 : r * (2 * t) ≤ r * r := by
      calc r * (2 * t) = r * t * 2 := by ring
        _ ≤ r * r := h2
    exact Nat.le_of_mul_le_mul_left h3 hrpos
  have ht : (t:ℝ) ≤ r / 2 := by
    have : ((2 * t : ℕ) : ℝ) ≤ r := by exact_mod_cast h2t
    push_cast at this; linarith
  have hdnn : (0:ℝ) ≤ d := by positivity
  have htnn : (0:ℝ) ≤ t := by positivity
  have hK : 2 * (d:ℝ) ^ 2 + d + 12 + t * ((d:ℝ) + 13) ≤ 0.006 * ((r:ℝ) * r) := by
    have e1 : (d:ℝ) ^ 2 ≤ ((r:ℝ) / 100) ^ 2 := pow_le_pow_left₀ hdnn hd2 2
    have e2 : (t:ℝ) * ((d:ℝ) + 13) ≤ ((r:ℝ) / 2) * ((r:ℝ) / 100 + 13) :=
      mul_le_mul ht (by linarith) (by linarith) (by linarith)
    nlinarith
  have hw0 : (0:ℝ) ≤ s.width := by positivity
  have hw : (s.width:ℝ) ≤ 0.012 * ((r:ℝ) * r) := by linarith
  have hkK : k ≤ 0.006 * ((r:ℝ) * r) := by linarith
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = ((rightFree s).card : ℝ) := ⟨_, rfl⟩
  have haN : 0.488 * ((r:ℝ) * r) ≤ a := by
    have := BoostAux.card_rightFree s
    rw [← ha] at this
    push_cast at this
    linarith
  have hapos : 0 < a := by nlinarith
  obtain ⟨qs, hsub, hb, hdis, hsum, hQ⟩ := decompose (r * r) hN2 s R hbal.1 z hzs k hk P d 0 hP false
  have hQb : ∀ Q ∈ qs, 0.967 * a * ((slice Q z).card : ℝ) ≤
      ((multiSlice Q (flipJ z s)).card : ℝ) := by
    intro Q hQq
    obtain ⟨s', hext, hz', hbalQ, hdw, _⟩ := hQ Q hQq
    have hdw' : (s'.width : ℝ) - s.width ≤ 0.013 * a := by push_cast at hdw; nlinarith
    exact BoostAux.perQ s s' hext z hz' Q hbalQ a ha hdw'
  have hB : 0.967 * a * ∑ Q ∈ qs, ((slice Q z).card : ℝ) ≤
      ∑ Q ∈ qs, ((multiSlice Q (flipJ z s)).card : ℝ) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum hQb
  have hC := BoostAux.sum_multiSlice_le R qs (flipJ z s) P.eval false hsub hb hdis
  have hD : ((multiSlice R (flipJ z s)).card : ℝ) ≤ 1.0201 * a * (slice R z).card := by
    rw [ha]; exact BoostAux.ratioJ s z hzs R hbal
  have hE : ((((multiSlice R (flipJ z s)).filter (fun p => P.eval p.1 p.2 = false)).card : ℝ)) ≤
      0.32 * ((multiSlice R (flipJ z s)).card : ℝ) := by
    set T := multiSlice R (flipJ z s)
    have h1 : T.filter (fun p => P.eval p.1 p.2 = false) ⊆
        T.filter (fun p => ¬ F' p.1 p.2 = true) ∪ T.filter (fun p => P.eval p.1 p.2 ≠ F' p.1 p.2) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_union] at hp ⊢
      by_cases hf : F' p.1 p.2 = true
      · right; exact ⟨hp.1, by rw [hp.2, hf]; simp⟩
      · left; exact ⟨hp.1, hf⟩
    have h2 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
    have h3 := Finset.card_filter_add_card_filter_not (s := T) (fun p => F' p.1 p.2 = true)
    have h2' : ((T.filter (fun p => P.eval p.1 p.2 = false)).card : ℝ) ≤
        ((T.filter (fun p => ¬ F' p.1 p.2 = true)).card : ℝ) +
          ((T.filter (fun p => P.eval p.1 p.2 ≠ F' p.1 p.2)).card : ℝ) := by exact_mod_cast h2
    have h3' : ((T.filter (fun p => F' p.1 p.2 = true)).card : ℝ) +
        ((T.filter (fun p => ¬ F' p.1 p.2 = true)).card : ℝ) = (T.card : ℝ) := by exact_mod_cast h3
    unfold errCount at herr
    linarith
  have hX : (((slice R z).filter (fun p => P.eval p.1 p.2 = false)).card : ℝ) +
      (((slice R z).filter (fun p => P.eval p.1 p.2 = true)).card : ℝ) = ((slice R z).card : ℝ) := by
    have h3 := Finset.card_filter_add_card_filter_not (s := slice R z) (fun p => P.eval p.1 p.2 = true)
    have h4 : (slice R z).filter (fun p => ¬ P.eval p.1 p.2 = true) =
        (slice R z).filter (fun p => P.eval p.1 p.2 = false) :=
      Finset.filter_congr (fun p _ => by simp)
    rw [h4] at h3
    have : (((slice R z).filter (fun p => P.eval p.1 p.2 = true)).card : ℝ) +
        (((slice R z).filter (fun p => P.eval p.1 p.2 = false)).card : ℝ) = ((slice R z).card : ℝ) := by
      exact_mod_cast h3
    linarith
  have hpow : (2:ℝ) ^ (-(((0:ℕ):ℝ) + 4)) = 1 / 16 := by
    rw [show -(((0:ℕ):ℝ) + 4) = -((4:ℕ):ℝ) by push_cast; ring, Real.rpow_neg (by norm_num),
      Real.rpow_natCast]
    norm_num
  rw [hpow] at hsum
  exact BoostAux.final_arith a _ _ _ _ _ _ _ hapos (by positivity) hX hsum hB hC hE hD
