-- Prove2me | solution 9 for SensitivityCampaign.reach_215
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Igor Valuev
-- created : 2026-11-27T09:33:33.408914+00:00
-- url     : https://prove2.me/submissions/633bddea-fa61-4578-b18d-f6608d48bdff
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_b4.hex_4a.Thm_SensitivityVariableWord_exists_215_word
import Theorems.hex_02.hex_3c.Thm_SensitivityVariableWord_certificate_iff_word
import Theorems.hex_dd.hex_31.Thm_SensitivityProfileCycle_finite_seeds
import Theorems.hex_ff.hex_43.Thm_SensitivityCampaign_finite_certificate_rational
import Theorems.hex_c4.hex_e6.Thm_OAI_Paper320_blockSensitivityAt_compose_zero_le
import Theorems.hex_2f.hex_cf.Thm_OAI_Paper320_exists_blockSensitivityAt_family
import Theorems.hex_1f.hex_bb.Thm_OAI_Paper320_le_blockSensitivityAt_of_family
import Theorems.hex_ec.hex_8d.Thm_sensitivity_explicit_integer_amplification

open OAI.Paper320 SensitivityCampaign

-- A leaf can change the composite output precisely when both Boolean gates
-- on the path from that leaf are sensitive.
private theorem local_compose {I J : Type} [Fintype I] [Fintype J]
    (f : (I → Bool) → Bool) (g : (J → Bool) → Bool) (x : I × J → Bool) :
    sensitivityAt (compose f g) x =
      ∑ i ∈ Finset.univ.filter (fun i =>
        f (flip (fun k => g (fun j => x (k, j))) {i}) ≠ compose f g x),
        sensitivityAt g (fun j => x (i, j)) := by
  classical
  let y := fun i => g (fun j => x (i, j))
  have changes (i : I) (j : J) :
      compose f g (flip x {(i, j)}) ≠ compose f g x ↔
        g (flip (fun a => x (i, a)) {j}) ≠ y i ∧ f (flip y {i}) ≠ f y := by
    have row (k : I) : (fun a => flip x {(i, j)} (k, a)) =
        if k = i then flip (fun a => x (k, a)) {j} else (fun a => x (k, a)) := by
      funext a
      by_cases hk : k = i <;> by_cases ha : a = j <;> simp [OAI.Paper320.flip, hk, ha]
    by_cases h : g (flip (fun a => x (i, a)) {j}) = y i
    · have same : (fun k => g (fun a => flip x {(i, j)} (k, a))) = y := by
        funext k
        rw [row]
        by_cases hk : k = i
        · subst k
          simpa using h
        · simp [hk, y]
      simp [compose, same, h, y]
    · have toggles : g (flip (fun a => x (i, a)) {j}) = !(y i) := by
        cases hv : g (flip (fun a => x (i, a)) {j}) <;> cases hy : y i <;> simp_all
      have changed : (fun k => g (fun a => flip x {(i, j)} (k, a))) = flip y {i} := by
        funext k
        rw [row]
        by_cases hk : k = i
        · subst k
          simpa [OAI.Paper320.flip] using toggles
        · simp [hk, OAI.Paper320.flip, y]
      simp [compose, changed, h, y]
  simp only [sensitivityAt, Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  change (∑ j : J, if compose f g (flip x {(i, j)}) ≠ compose f g x then 1 else 0) =
    if f (flip y {i}) ≠ f y then
      (∑ j : J, if g (flip (fun a => x (i, a)) {j}) ≠ y i then 1 else 0) else 0
  simp only [changes]
  by_cases hi : f (flip y {i}) ≠ f y <;> simp [hi]

-- Transport a function on a finite product to the platform's Fin-indexed cube.
private theorem relabel {I J : Type} [Fintype I] [Fintype J] (e : I ≃ J)
    (g : (I → Bool) → Bool) :
    let g' : (J → Bool) → Bool := fun x => g (x ∘ e)
    (∀ x, sensitivityAt g' x = sensitivityAt g (x ∘ e)) ∧
      blockSensitivityAt g (fun _ => false) ≤ blockSensitivityAt g' (fun _ => false) := by
  classical
  dsimp only
  have flip_map (x : J → Bool) (b : Finset I) :
      flip x (b.map e.toEmbedding) ∘ e = flip (x ∘ e) b := by
    funext i
    simp [OAI.Paper320.flip]
  constructor
  · intro x
    unfold sensitivityAt
    symm
    apply Finset.card_equiv e
    intro i
    have he : flip x {e i} ∘ e = flip (x ∘ e) {i} := by
      simpa using flip_map x {i}
    simp [he]
  · obtain ⟨s, hcard, hd, hb⟩ := exists_blockSensitivityAt_family g (fun _ => false)
    have h := le_blockSensitivityAt_of_family (fun x : J → Bool => g (x ∘ e))
      (fun _ => false) (fun k : s => k.val.map e.toEmbedding)
      (fun k => (hb k.val k.property).1.map)
      (fun k l hkl => (Finset.disjoint_map _).mpr
        (hd _ k.property _ l.property (fun eq => hkl (Subtype.ext eq))))
      (fun k => by
        rw [flip_map]
        exact (hb k.val k.property).2)
    simpa only [Fintype.card_coe, hcard] using h

private theorem weighted_iterates {n : ℕ} (f : (Fin n → Bool) → Bool)
    (w : Bool → ℕ) (A D B : ℕ) (hf : f (fun _ => false) = false)
    (hw : ∀ b, 0 < w b) (hb : B ≤ blockSensitivityAt f (fun _ => false))
    (hrow : ∀ x, D * (∑ i ∈ Finset.univ.filter
        (fun i => f (flip x {i}) ≠ f x), w (x i)) ≤ A * w (f x)) (k : ℕ) :
    ∃ (m : ℕ) (g : (Fin m → Bool) → Bool),
      g (fun _ => false) = false ∧
      B ^ (k + 1) ≤ blockSensitivityAt g (fun _ => false) ∧
      ∀ x, D ^ (k + 1) * sensitivityAt g x ≤ A ^ (k + 1) * w (g x) := by
  classical
  induction k with
  | zero =>
    refine ⟨n, f, hf, by simpa using hb, ?_⟩
    intro x
    simp only [Nat.zero_add, pow_one]
    refine le_trans (Nat.mul_le_mul_left D ?_) (hrow x)
    unfold sensitivityAt
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun i _ => hw (x i)
  | succ k ih =>
    obtain ⟨m, g, hg, hblocks, hsens⟩ := ih
    let e := finProdFinEquiv (m := n) (n := m)
    let h : (Fin (n * m) → Bool) → Bool := fun x => compose f g (x ∘ e)
    obtain ⟨relabel_s, relabel_b⟩ := relabel e (compose f g)
    refine ⟨n * m, h, ?_, ?_, ?_⟩
    · simpa [h, compose, Function.comp_def, hg] using hf
    · calc
        B ^ (k + 1 + 1) = B * B ^ (k + 1) := pow_succ' _ _
        _ ≤ _ := Nat.mul_le_mul hb hblocks
        _ ≤ _ := blockSensitivityAt_compose_zero_le f g hg
        _ ≤ _ := relabel_b
    · intro x
      let z := x ∘ e
      let y := fun i => g (fun j => z (i, j))
      let s := Finset.univ.filter (fun i => f (flip y {i}) ≠ f y)
      have hsum : D ^ (k + 1) * sensitivityAt (compose f g) z ≤
          A ^ (k + 1) * ∑ i ∈ s, w (y i) := by
        rw [local_compose, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ => hsens _
      calc
        D ^ (k + 1 + 1) * sensitivityAt h x =
            D * (D ^ (k + 1) * sensitivityAt (compose f g) z) := by
              rw [pow_succ', ← mul_assoc, ← relabel_s x]
        _ ≤ D * (A ^ (k + 1) * ∑ i ∈ s, w (y i)) := Nat.mul_le_mul_left _ hsum
        _ = A ^ (k + 1) * (D * ∑ i ∈ s, w (y i)) := by ac_rfl
        _ ≤ A ^ (k + 1) * (A * w (f y)) := Nat.mul_le_mul_left _ (hrow y)
        _ = A ^ (k + 1 + 1) * w (h x) := by
          change _ = A ^ (k + 1 + 1) * w (f y)
          rw [pow_succ A (k + 1), mul_assoc]

-- A strict rational gap eventually absorbs the initial weight overhead.
private theorem rate_of_gap {n : ℕ} (f : (Fin n → Bool) → Bool)
    (w : Bool → ℕ) (A D B p q : ℕ) (hf : f (fun _ => false) = false)
    (hw : ∀ b, 0 < w b) (hD : 0 < D) (hDA : D < A) (hB : 1 < B)
    (hb : B ≤ blockSensitivityAt f (fun _ => false))
    (hrow : ∀ x, D * (∑ i ∈ Finset.univ.filter
        (fun i => f (flip x {i}) ≠ f x), w (x i)) ≤ A * w (f x))
    (hq : 0 < q) (gap : A ^ p < B ^ q * D ^ p) :
    AchievesExponent ((p : ℝ) / (q : ℝ)) := by
  classical
  let W := max 2 (max (w false) (w true))
  have hwW (b : Bool) : w b ≤ W := by cases b <;> simp [W]
  let k := W ^ p * A ^ p
  let m := k + 1
  have hA : 0 < A := hD.trans hDA
  have absorb : W ^ p * (A ^ p) ^ m < (B ^ q * D ^ p) ^ m := by
    simpa [m, k] using sensitivity_explicit_integer_amplification (W ^ p)
      (A ^ p) (B ^ q * D ^ p) 1 1 (by positivity) (by simpa using gap)
  obtain ⟨l, g, _, hgb, hgs⟩ := weighted_iterates f w A D B hf hw hb hrow k
  let : DecidableEq (Fin l) := Classical.decEq _
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (sensitivityAt g)
  have hsx : sensitivity g = sensitivityAt g x := hx
  let T := max 2 (sensitivity g)
  have bound : D ^ m * T ≤ W * A ^ m := by
    dsimp only [T]
    rw [mul_max]
    apply max_le
    · rw [Nat.mul_comm W]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left hDA.le _) (le_max_left _ _)
    · rw [hsx, Nat.mul_comm W]
      exact (hgs x).trans (Nat.mul_le_mul_left _ (hwW _))
  have powers : (D ^ m) ^ p * T ^ p ≤ (D ^ m) ^ p * (B ^ m) ^ q := calc
    (D ^ m) ^ p * T ^ p = (D ^ m * T) ^ p := (mul_pow _ _ _).symm
    _ ≤ (W * A ^ m) ^ p := Nat.pow_le_pow_left bound p
    _ = W ^ p * (A ^ p) ^ m := by simp only [mul_pow, ← pow_mul]; ac_rfl
    _ ≤ (B ^ q * D ^ p) ^ m := absorb.le
    _ = (D ^ m) ^ p * (B ^ m) ^ q := by simp only [mul_pow, ← pow_mul]; ac_rfl
  have hT : 1 < T := lt_of_lt_of_le (by decide : 1 < 2) (le_max_left _ _)
  exact finite_certificate_rational g (fun _ => false) T (B ^ m) p q hT
    (Nat.one_lt_pow (Nat.succ_ne_zero _) hB) hq (le_max_right _ _) hgb
    (Nat.le_of_mul_le_mul_left powers (by positivity))

private theorem gap_below_endpoint (A D B p q k : ℕ) (hD : 0 < D) (hDA : D < A)
    (hp : 0 < p) (endpoint : A ^ p ≤ B ^ q * D ^ p) :
    A ^ (p * (k + 1) - 1) < B ^ (q * (k + 1)) * D ^ (p * (k + 1) - 1) := by
  let a := p * (k + 1) - 1
  have pos : 0 < p * (k + 1) := Nat.mul_pos hp (Nat.succ_pos _)
  have ha : p * (k + 1) = a + 1 := by dsimp [a]; omega
  have hA : 0 < A := hD.trans hDA
  have fact : D * A ^ a < D * (B ^ (q * (k + 1)) * D ^ a) := calc
    D * A ^ a < A * A ^ a := Nat.mul_lt_mul_of_pos_right hDA (pow_pos hA _)
    _ = (A ^ p) ^ (k + 1) := by rw [← pow_mul, ha, pow_succ' A a]
    _ ≤ (B ^ q * D ^ p) ^ (k + 1) := Nat.pow_le_pow_left endpoint _
    _ = D * (B ^ (q * (k + 1)) * D ^ a) := by
      rw [mul_pow, ← pow_mul, ← pow_mul, ha, pow_succ' D a]
      ac_rfl
  exact (Nat.mul_lt_mul_left hD).mp fact

-- The non-strict endpoint follows by approaching it through strict rational bounds.
private theorem two_weight_finite_certificate {n : ℕ} (f : (Fin n → Bool) → Bool)
    (w : Bool → ℕ) (A D B p q : ℕ) (hf : f (fun _ => false) = false)
    (hw : ∀ b, 0 < w b) (hD : 0 < D) (hDA : D < A) (hB : 1 < B)
    (hp : 0 < p) (hq : 0 < q) (hb : B ≤ blockSensitivityAt f (fun _ => false))
    (hrow : ∀ x, D * (∑ i ∈ Finset.univ.filter
        (fun i => f (flip x {i}) ≠ f x), w (x i)) ≤ A * w (f x))
    (endpoint : A ^ p ≤ B ^ q * D ^ p) :
    SensitivityCampaign.AchievesExponent ((p : ℝ) / (q : ℝ)) := by
  intro ε hε S hS
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (mul_pos hqR hε)
  let a := p * (k + 1) - 1
  let b := q * (k + 1)
  let r : ℝ := (a : ℝ) / (b : ℝ)
  have hbpos : 0 < b := Nat.mul_pos hq (Nat.succ_pos _)
  have rate : AchievesExponent r := rate_of_gap f w A D B a b hf hw hD hDA hB hb hrow
    hbpos (gap_below_endpoint A D B p q k hD hDA hp endpoint)
  have scale : 1 < (q : ℝ) * ε * ((k : ℝ) + 1) :=
    (div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)).mp hk
  have ha : (a : ℝ) + 1 = (p : ℝ) * ((k : ℝ) + 1) := by
    have pos : 0 < p * (k + 1) := Nat.mul_pos hp (Nat.succ_pos _)
    exact_mod_cast (show a + 1 = p * (k + 1) by dsimp [a]; omega)
  have hbc : (b : ℝ) = (q : ℝ) * ((k : ℝ) + 1) := by simp [b]
  have cancel : (p : ℝ) / q * (q * ((k : ℝ) + 1)) = p * ((k : ℝ) + 1) := by
    rw [← mul_assoc, div_mul_cancel₀ _ hqR.ne']
  have close : (p : ℝ) / q - ε < r := by
    dsimp only [r]
    rw [lt_div_iff₀ (by exact_mod_cast hbpos : (0 : ℝ) < b), sub_mul, hbc, cancel]
    nlinarith only [scale, ha]
  obtain ⟨N, g, hSg, hbs⟩ := rate (r - ((p : ℝ) / q - ε)) (sub_pos.mpr close) S hS
  exact ⟨N, g, hSg, by simpa only [sub_sub_cancel] using hbs⟩

private theorem normalize_output {n : ℕ} (f : (Fin n → Bool) → Bool) :
    ∃ g : (Fin n → Bool) → Bool, g (fun _ => false) = false ∧
      sensitivity g = sensitivity f ∧
      blockSensitivityAt g (fun _ => false) = blockSensitivityAt f (fun _ => false) := by
  classical
  cases hz : f (fun _ => false) with
  | false => exact ⟨f, hz, rfl, rfl⟩
  | true =>
    refine ⟨fun x => !(f x), by simp [hz], ?_, ?_⟩
    · unfold sensitivity
      congr 1
      funext x
      unfold sensitivityAt
      congr 1
      ext i
      simp
    · unfold blockSensitivityAt
      congr 1
      funext blocks
      split_ifs <;> simp_all
      grind

theorem solution : SensitivityCampaign.AchievesExponent (2.15 : ℝ) := by
  obtain ⟨c, hR, gap⟩ := SensitivityVariableWord.certificate_iff_word.mpr
    SensitivityVariableWord.exists_215_word
  obtain ⟨C, hC, seeds⟩ := SensitivityProfileCycle.finite_seeds c
  let G := c.vertices ^ c.period
  let m := C ^ 43 * c.radius ^ 43 + 1
  let A := C * c.radius ^ m
  let B := G ^ m
  have hRpos : 0 < c.radius := Nat.zero_lt_one.trans hR
  have hA : 1 < A :=
    hC.trans_le (Nat.le_mul_of_pos_right C (Nat.pow_pos hRpos))
  have hG : 1 < G := Nat.one_lt_pow (Nat.ne_of_gt c.period_pos) c.vertices_gt_one
  have hB : 1 < B := Nat.one_lt_pow (Nat.succ_ne_zero _) hG
  have bound : A ^ 43 < B ^ 20 :=
    sensitivity_explicit_integer_amplification C c.radius G 43 20 hRpos gap
  obtain ⟨n, f, hs, hb⟩ := seeds m
  obtain ⟨g, hg, hgs, hgb⟩ := normalize_output f
  have rows (x : Fin n → Bool) :
      1 * (∑ i ∈ Finset.univ.filter (fun i => g (flip x {i}) ≠ g x), (1 : ℕ)) ≤ A * 1 := by
    have at_le : sensitivityAt g x ≤ sensitivity g := by
      let : DecidableEq (Fin n) := Classical.decEq _
      unfold sensitivity
      exact Finset.le_sup (Finset.mem_univ x)
    simpa [sensitivityAt] using at_le.trans (hgs.trans_le hs)
  rw [show (2.15 : ℝ) = 43 / 20 by norm_num]
  exact two_weight_finite_certificate g (fun _ => 1) A 1 B 43 20 hg
    (by decide) (by decide) hA hB (by decide) (by decide)
    (hb.trans_eq hgb.symm) rows (by simpa using bound.le)
