-- Prove2me | solution 1 for PaceSSSP517.Certified.failure_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T06:52:20.073248+00:00
-- url     : https://prove2.me/submissions/eba7df5b-1e3b-488c-b2d3-33ea41efc865

import Theorems.hex_cb.hex_6c.Thm_PaceSSSP517_Certified_advance_spec
import Theorems.hex_14.hex_56.Thm_PaceSSSP517_Certified_traj_structure2
import Theorems.hex_b9.hex_21.Thm_PaceSSSP517_Certified_potential
import Theorems.hex_a3.hex_0c.Thm_PaceSSSP517_Certified_monotonicity_no_refailure
set_option autoImplicit false
open scoped ENNReal NNReal
open Classical
namespace PaceSSSP517.Certified
theorem fb_traj_snoc {n : ℕ} (G : WeightedGraph n) (H : Finset (Edge n)) (s₀ : Fin n)
    (k : ℕ) (ε : ℝ) (L : List (Finset (Edge n))) (F : Finset (Edge n)) :
    trajectory G H s₀ k ε (L ++ [F]) = advance G H s₀ k ε (trajectory G H s₀ k ε L) F := by
  unfold trajectory; rw [List.foldl_append]; rfl
theorem fb_Qform {n : ℕ} (G : WeightedGraph n) (H : Finset (Edge n)) (s₀ : Fin n)
    (k : ℕ) (ε : ℝ) (L : List (Finset (Edge n))) :
    (trajectory G H s₀ k ε L).Q =
      G.edges.card * ((trajectory G H s₀ k ε L).rounds.map (fun t => 1 + t.c)).prod := by
  induction L using List.reverseRecOn with
  | nil => simp [trajectory, initial]
  | append_singleton L F ih =>
    rw [fb_traj_snoc]
    obtain ⟨t, ht, -⟩ := advance_spec G H s₀ k ε (trajectory G H s₀ k ε L) F
    rw [ht]
    simp only [List.map_append, List.prod_append, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one]
    rw [ih]; ring
theorem fb_mu {n : ℕ} (G : WeightedGraph n) (H : Finset (Edge n)) (s₀ : Fin n)
    (k : ℕ) (ε : ℝ) (L : List (Finset (Edge n))) :
    ∀ t ∈ (trajectory G H s₀ k ε L).rounds, 1 ≤ t.mu ∧ (t.bulk = false → 1 + root n k ≤ t.mu) := by
  have hr : 0 ≤ root n k := Real.rpow_nonneg (Nat.cast_nonneg _) _
  induction L using List.reverseRecOn with
  | nil => simp [trajectory, initial]
  | append_singleton L F ih =>
    rw [fb_traj_snoc]
    obtain ⟨t, ht, -, -, -, -, -, hmu, -⟩ := advance_spec G H s₀ k ε (trajectory G H s₀ k ε L) F
    rw [ht]
    intro t' ht'
    simp only [List.mem_append, List.mem_singleton] at ht'
    rcases ht' with h | rfl
    · exact ih t' h
    · have hm : 1 + root n k ≤ multiplier n k ((trajectory G H s₀ k ε L).rounds.length + 1) ε
          (violatingWeight G (trajectory G H s₀ k ε L)
            (localProfile G (roundGraph G H (trajectory G H s₀ k ε L) F) s₀) /
            (trajectory G H s₀ k ε L).Q) := le_max_right _ _
      cases hb : t'.bulk
      · rw [hb] at hmu; simp only [Bool.false_eq_true, if_false] at hmu
        rw [hmu]; exact ⟨by linarith, fun _ => hm⟩
      · rw [hb] at hmu; simp only [if_true] at hmu
        rw [hmu]; exact ⟨le_refl _, fun h => by simp at h⟩
theorem fb_count_snoc {n : ℕ} (G : WeightedGraph n) (L : List (Round n)) (x : Round n) (e : Edge n) :
    failureCount G (L ++ [x]) e = failureCount G L e + if fails G x.d e then 1 else 0 := by
  unfold failureCount
  rw [List.filter_append, List.length_append]
  by_cases h : fails G x.d e <;> simp [h]
theorem fb_count_split {n : ℕ} (G : WeightedGraph n) (L : List (Round n)) (e : Edge n) :
    failureCount G L e = (L.filter (fun t => fails G t.d e ∧ t.bulk = false)).length +
      (L.filter (fun t => fails G t.d e ∧ t.bulk = true)).length := by
  unfold failureCount
  induction L with
  | nil => simp
  | cons y L ih =>
    simp only [List.filter_cons]
    by_cases h : fails G y.d e <;> cases hb : y.bulk <;> simp [h, hb, ih] <;> omega
theorem fb_pairwise {n : ℕ} (G : WeightedGraph n) (e : Edge n) (L : List (Round n)) (x : Round n)
    (hP : (L ++ [x]).Pairwise (fun t t' => t.bulk = true → fails G t.d e → ¬ fails G t'.d e)) :
    (L.filter (fun t => fails G t.d e ∧ t.bulk = true)).length +
      (if fails G x.d e then 1 else 0) ≤ 1 := by
  induction L with
  | nil => simp; split_ifs <;> omega
  | cons y L ih =>
    rw [List.cons_append, List.pairwise_cons] at hP
    obtain ⟨h1, h2⟩ := hP
    by_cases hy : fails G y.d e ∧ y.bulk = true
    · have hz : ∀ z ∈ L ++ [x], ¬ fails G z.d e := fun z hz => h1 z hz hy.2 hy.1
      have hL : L.filter (fun t => fails G t.d e ∧ t.bulk = true) = [] := by
        rw [List.filter_eq_nil_iff]
        intro z hzL; have := hz z (List.mem_append_left _ hzL); simp [this]
      have hx : ¬ fails G x.d e := hz x (by simp)
      rw [List.filter_cons_of_pos (by simpa using hy), hL]; simp [hx]
    · rw [List.filter_cons_of_neg (by simpa using hy)]; exact ih h2
theorem fb_prod {n : ℕ} (G : WeightedGraph n) (e : Edge n) (ρ : ℝ) (hρ : 1 ≤ ρ) (L : List (Round n))
    (hL : ∀ t ∈ L, 1 ≤ t.mu ∧ (t.bulk = false → ρ ≤ t.mu)) :
    ρ ^ (L.filter (fun t => fails G t.d e ∧ t.bulk = false)).length ≤
      (L.map (fun t => if fails G t.d e then t.mu else 1)).prod := by
  induction L with
  | nil => simp
  | cons y L ih =>
    have ih' := ih (fun t ht => hL t (List.mem_cons_of_mem _ ht))
    obtain ⟨hy1, hy2⟩ := hL y (List.mem_cons_self)
    have hpos : 0 ≤ (L.map (fun t => if fails G t.d e then t.mu else 1)).prod := by
      apply List.prod_nonneg; intro a ha
      simp only [List.mem_map] at ha; obtain ⟨t, ht, rfl⟩ := ha
      have := (hL t (List.mem_cons_of_mem _ ht)).1
      split_ifs <;> linarith
    rw [List.map_cons, List.prod_cons]
    by_cases hc : fails G y.d e ∧ y.bulk = false
    · rw [List.filter_cons_of_pos (by simpa using hc), List.length_cons, pow_succ, if_pos hc.1]
      have := hy2 hc.2
      calc ρ ^ _ * ρ ≤ (L.map (fun t => if fails G t.d e then t.mu else 1)).prod * y.mu :=
            mul_le_mul ih' this (by linarith) hpos
        _ = _ := by ring
    · rw [List.filter_cons_of_neg (by simpa using hc)]
      have hy : 1 ≤ (if fails G y.d e then y.mu else 1) := by split_ifs <;> linarith
      calc ρ ^ _ = 1 * ρ ^ _ := by ring
        _ ≤ _ := mul_le_mul hy ih' (by positivity) (by linarith)
theorem fb_arith (n k R m f : ℕ) (ε : ℝ) (hp : Parameters n k ε) (hR1 : 1 ≤ R)
    (hR : R ≤ roundCap k ε) (hm1 : 1 ≤ m) (hm : m ≤ n * n)
    (h : (1 + root n k) ^ f ≤ (m : ℝ) * R * Real.exp (ε * ((R : ℝ) - 1) / (5 * k))) :
    (f : ℝ) ≤ 26 / 5 * k := by
  obtain ⟨hk2, hε0, hε1, hkL, hkn⟩ := hp
  have hk2' : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have hk0 : (0 : ℝ) < k := by linarith
  have hnpos : (0 : ℝ) < n := by
    by_contra hc; push Not at hc
    have : ε * (n : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hε0.le hc
    nlinarith
  set L := Real.log n with hLdef
  have hL0 : 0 < L := by linarith
  have hroot : 0 ≤ root n k := Real.rpow_nonneg hnpos.le _
  have hlogroot : L / k ≤ Real.log (1 + root n k) := by
    have h1 : Real.log (root n k) = 1 / k * L := by
      unfold root; rw [Real.log_rpow hnpos]
    have hr0 : 0 < root n k := Real.rpow_pos_of_pos hnpos _
    have h2 : Real.log (root n k) ≤ Real.log (1 + root n k) :=
      Real.log_le_log hr0 (by linarith)
    rw [h1] at h2; calc L / k = 1 / k * L := by ring
      _ ≤ _ := h2
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hR1' : (1 : ℝ) ≤ R := by exact_mod_cast hR1
  have hlog : (f : ℝ) * Real.log (1 + root n k) ≤
      Real.log m + Real.log R + ε * ((R : ℝ) - 1) / (5 * k) := by
    have hpos1 : 0 < (1 + root n k) ^ f := by positivity
    have := Real.log_le_log hpos1 h
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_exp] at this
    exact this
  have hlm : Real.log m ≤ 2 * L := by
    have : (m : ℝ) ≤ (n : ℝ) ^ 2 := by rw [sq]; exact_mod_cast hm
    calc Real.log m ≤ Real.log ((n : ℝ) ^ 2) := Real.log_le_log (by linarith) this
      _ = 2 * L := by rw [Real.log_pow, hLdef]; norm_num
  have hceil : (R : ℝ) < 11 * (k : ℝ) ^ 2 / ε + 1 := by
    have h1 : (R : ℝ) ≤ (roundCap k ε : ℝ) := by exact_mod_cast hR
    have h2 : (roundCap k ε : ℝ) < 11 * (k : ℝ) ^ 2 / ε + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    linarith
  have hRn : (R : ℝ) ≤ n := by
    have h3 : 11 * (k : ℝ) ^ 2 / ε + 1 ≤ 12 * (k : ℝ) ^ 2 / ε := by
      rw [div_add_one hε0.ne', div_le_div_iff_of_pos_right hε0]; nlinarith
    have h4 : 12 * (k : ℝ) ^ 2 / ε ≤ n := by
      rw [div_le_iff₀ hε0]; linarith
    linarith
  have hlR : Real.log R ≤ L := Real.log_le_log (by linarith) hRn
  have hexp : ε * ((R : ℝ) - 1) / (5 * k) ≤ 11 * k / 5 := by
    have h1 : ε * ((R : ℝ) - 1) ≤ 11 * (k : ℝ) ^ 2 := by
      have : (R : ℝ) - 1 ≤ 11 * (k : ℝ) ^ 2 / ε := by linarith
      calc ε * ((R : ℝ) - 1) ≤ ε * (11 * (k : ℝ) ^ 2 / ε) :=
            mul_le_mul_of_nonneg_left this hε0.le
        _ = 11 * (k : ℝ) ^ 2 := by field_simp
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hf0 : (0 : ℝ) ≤ f := Nat.cast_nonneg _
  have key : (f : ℝ) * (L / k) ≤ 3 * L + 11 * k / 5 := by
    have := mul_le_mul_of_nonneg_left hlogroot hf0
    linarith
  have key2 : (f : ℝ) * L ≤ 26 / 5 * k * L := by
    have e1 : (f : ℝ) * L = k * ((f : ℝ) * (L / k)) := by field_simp
    rw [e1]
    have : (k : ℝ) * ((f : ℝ) * (L / k)) ≤ k * (3 * L + 11 * k / 5) :=
      mul_le_mul_of_nonneg_left key hk0.le
    nlinarith
  exact le_of_mul_le_mul_right key2 hL0
theorem fb_getD_take {α : Type*} (l : List α) (i m : ℕ) (h : i < m) (d : α) :
    (l.take m).getD i d = l.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_take, h]
theorem fb_exec {n : ℕ} (L : List (Round n)) (x : Round n) (hL : ∀ t ∈ L, t.stopping = false) :
    execution (L ++ [x]) = L ++ [x] := by
  induction L with
  | nil => simp only [List.nil_append, execution]; split_ifs <;> rfl
  | cons y L ih =>
    have hy := hL y List.mem_cons_self
    rw [List.cons_append, execution, if_neg (by simp [hy]),
      ih (fun t ht => hL t (List.mem_cons_of_mem _ ht))]
theorem fb_main (n k : ℕ) (ε : ℝ) (G : WeightedGraph n) (H : Finset (Edge n))
    (s₀ : Fin n)
    (hparams : Parameters n k ε) (hG : Connected G.edges)
    (hH : IsSpanner G H (2 * (k : ℝ) - 1 + ε))
    (Fs : List (Finset (Edge n))) (hFs : SampleTrace G H s₀ k ε Fs)
    (hpos : 1 ≤ Fs.length) (hcap : Fs.length ≤ roundCap k ε)
    (hns : ∀ t ∈ (trajectory G H s₀ k ε Fs).rounds.dropLast, t.stopping = false)
    (hgood : ∀ i < Fs.length - 1,
      violatingWeight G (trajectory G H s₀ k ε (Fs.take i))
        (freshProfile G H s₀ (trajectory G H s₀ k ε (Fs.take i)) (Fs.getD i ∅)) ≤
        2 * theta n k ε * (trajectory G H s₀ k ε (Fs.take i)).Q) :
    ∀ e ∈ G.edges,
      (failureCount G (trajectory G H s₀ k ε Fs).rounds e : ℝ) ≤ 53 / 10 * k + 1 := by
  intro e he
  have hne : G.edges.Nonempty := ⟨e, he⟩
  have TS := traj_structure2 G H s₀ k ε Fs
  dsimp only at TS
  obtain ⟨hlen, htake, hstep, -, -, -, -, -, -, -, -⟩ := TS
  set R := Fs.length with hRdef
  set ts := (trajectory G H s₀ k ε Fs).rounds with htsdef
  set a := trajectory G H s₀ k ε (Fs.take (R - 1)) with hadef
  have hats : a.rounds = ts.dropLast := by
    rw [hadef, htake (R - 1) (by omega), List.dropLast_eq_take, hlen]
  have hts_ne : ts ≠ [] := by
    intro h; rw [h] at hlen; simp at hlen; omega
  have hlenA : a.rounds.length = R - 1 := by rw [hats, List.length_dropLast, hlen]
  set x := ts.getLast hts_ne with hxdef
  have hsplit : ts = a.rounds ++ [x] := by
    rw [hats]; exact (List.dropLast_append_getLast hts_ne).symm
  have hnsA : ∀ t ∈ a.rounds, t.stopping = false := by rw [hats]; exact hns
  have hST : SampleTrace G H s₀ k ε (Fs.take (R - 1)) := by
    intro i hi
    simp only [List.length_take] at hi
    have h1 : (Fs.take (R - 1)).take i = Fs.take i := by
      rw [List.take_take]; congr 1; omega
    have h2 := fb_getD_take Fs i (R - 1) (by omega) ∅
    simp only [h1, h2]
    exact hFs i (by omega)
  have hPre : PreHistory G H s₀ k ε a := ⟨Fs.take (R - 1), hST, rfl, hnsA⟩
  have POT := potential n k ε G H s₀ hparams hG hH a hPre
  dsimp only at POT
  obtain ⟨hQsum, -, -, -, hsharp⟩ := POT
  have hrho : ∀ j ∈ past (a.rounds.length + 1 - 1), (roundAt a.rounds j).bulk = false →
      rhoAt G a.rounds j ≤ 2 * theta n k ε := by
    intro j hj _
    simp only [past, Finset.mem_Icc] at hj
    rw [hlenA] at hj
    obtain ⟨hj1, hj2⟩ := hj
    set i := j - 1 with hidef
    have hi : i < R - 1 := by omega
    set b := trajectory G H s₀ k ε (Fs.take i) with hbdef
    have hb := htake i (by omega)
    obtain ⟨t, hadv, -, htd, -⟩ := advance_spec G H s₀ k ε b (Fs.getD i ∅)
    have hs := hstep i (by omega)
    have hti : ts.take (i + 1) = b.rounds ++ [t] := by
      rw [← htake (i + 1) (by omega), hs, hadv]
    have hblen : b.rounds.length = i := by rw [hb, List.length_take, hlen]; omega
    have hround : roundAt a.rounds j = t := by
      unfold roundAt
      rw [hats, List.dropLast_eq_take, ← hidef, fb_getD_take ts i _ (by rw [hlen]; omega),
        ← fb_getD_take ts i (i + 1) (by omega), hti]
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_right, hblen]
    have htakeA : a.rounds.take (j - 1) = b.rounds := by
      rw [hats, List.dropLast_eq_take, List.take_take, hb]; congr 1; rw [hlen]; omega
    have hQb := (traj_structure2 G H s₀ k ε (Fs.take i)).2.2.2.2.2.2.2.2.2.2 hne
    have hqat : ∀ e', qat G a.rounds j e' = edgeWeight G b e' := by
      intro e'; unfold qat edgeWeight; rw [htakeA]
    have hQat : Qat G a.rounds j = b.Q := by
      unfold Qat; rw [htakeA, fb_Qform]
    unfold rhoAt
    rw [hround, hQat, div_le_iff₀ hQb.1]
    have hg := hgood i (by omega)
    unfold freshProfile at hg
    rw [← htd] at hg
    simp only [hqat]
    exact hg
  obtain ⟨-, hQle⟩ := hsharp hrho
  rw [show a.rounds.length + 1 = R by omega] at hQle
  have TSA := traj_structure2 G H s₀ k ε (Fs.take (R - 1))
  dsimp only at TSA
  have hw1 := TSA.2.2.2.2.2.2.2.2.1
  have hqQ : edgeWeight G a e ≤ a.Q := by
    rw [hQsum]
    exact Finset.single_le_sum (f := fun e' => edgeWeight G a e')
      (fun e' _ => le_trans zero_le_one (hw1 e')) he
  have hroot : 0 ≤ root n k := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hlow := fb_prod G e (1 + root n k) (by linarith) a.rounds
    (fun t ht => fb_mu G H s₀ k ε (Fs.take (R - 1)) t ht)
  set f' := (a.rounds.filter (fun t => fails G t.d e ∧ t.bulk = false)).length with hf'
  have hm1 : 1 ≤ G.edges.card := Finset.card_pos.2 hne
  have hmn : G.edges.card ≤ n * n := by
    have := Finset.card_le_univ G.edges
    simpa [Fintype.card_prod, Fintype.card_fin] using this
  have hfb : (f' : ℝ) ≤ 26 / 5 * k := by
    apply fb_arith n k R G.edges.card f' ε hparams hpos hcap hm1 hmn
    have : edgeWeight G a e = (a.rounds.map (fun t => if fails G t.d e then t.mu else 1)).prod := rfl
    calc (1 + root n k) ^ f' ≤ edgeWeight G a e := by rw [this]; exact hlow
      _ ≤ a.Q := hqQ
      _ ≤ _ := hQle
  have hexec : execution (trajectory G H s₀ k ε Fs).rounds = (trajectory G H s₀ k ε Fs).rounds := by
    rw [← htsdef, hsplit]; exact fb_exec _ _ hnsA
  have M31 := monotonicity_no_refailure n k ε G H s₀ hparams hG hH Fs hFs hexec
  have hP : ts.Pairwise (fun t t' => t.bulk = true → fails G t.d e → ¬ fails G t'.d e) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij hbk hfl
    have hiR : i + 1 ∈ past Fs.length := by
      simp only [past, Finset.mem_Icc]; rw [htsdef, hlen] at hi; omega
    have hjR : j + 1 ∈ past Fs.length := by
      simp only [past, Finset.mem_Icc]; rw [htsdef, hlen] at hj; omega
    have M := M31 (i + 1) hiR
    dsimp only at M
    have Mlast := M.2.2.2.2.2.2
    have hra : roundAt ts (i + 1) = ts[i] := by
      unfold roundAt; simp [List.getD_eq_getElem?_getD, hi]
    have hpj : profile ts (j + 1) = ts[j].d := by
      unfold profile; simp [List.getD_eq_getElem?_getD, hj]
    rw [← htsdef, hra] at Mlast
    have hstop : ts[i].stopping = false := by
      apply hns
      have hi' : i < ts.dropLast.length := by rw [List.length_dropLast]; omega
      have := List.getElem_mem hi'
      rwa [List.getElem_dropLast] at this
    have hviol : e ∈ violators G ts[i].d := by
      unfold violators; simp only [Finset.mem_filter]; exact ⟨he, hfl⟩
    have := Mlast hbk hstop e hviol (j + 1) hjR (by omega)
    rwa [hpj] at this
  rw [hsplit] at hP
  have hpw := fb_pairwise G e a.rounds x hP
  have hcnt : failureCount G (trajectory G H s₀ k ε Fs).rounds e ≤ f' + 1 := by
    rw [← htsdef, hsplit, fb_count_snoc, fb_count_split]
    omega
  have : (failureCount G (trajectory G H s₀ k ε Fs).rounds e : ℝ) ≤ f' + 1 := by
    exact_mod_cast hcnt
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  linarith
end PaceSSSP517.Certified
open PaceSSSP517.Certified in
theorem solution (n k : ℕ) (ε : ℝ) (G : WeightedGraph n) (H : Finset (Edge n))
    (s₀ : Fin n)
    (hparams : Parameters n k ε) (hG : Connected G.edges)
    (hH : IsSpanner G H (2 * (k : ℝ) - 1 + ε))
    (Fs : List (Finset (Edge n))) (hFs : SampleTrace G H s₀ k ε Fs)
    (hpos : 1 ≤ Fs.length) (hcap : Fs.length ≤ roundCap k ε)
    (hns : ∀ t ∈ (trajectory G H s₀ k ε Fs).rounds.dropLast, t.stopping = false)
    (hgood : ∀ i < Fs.length - 1,
      violatingWeight G (trajectory G H s₀ k ε (Fs.take i))
        (freshProfile G H s₀ (trajectory G H s₀ k ε (Fs.take i)) (Fs.getD i ∅)) ≤
        2 * theta n k ε * (trajectory G H s₀ k ε (Fs.take i)).Q) :
    ∀ e ∈ G.edges,
      (failureCount G (trajectory G H s₀ k ε Fs).rounds e : ℝ) ≤ 53 / 10 * k + 1 :=
  fb_main n k ε G H s₀ hparams hG hH Fs hFs hpos hcap hns hgood
