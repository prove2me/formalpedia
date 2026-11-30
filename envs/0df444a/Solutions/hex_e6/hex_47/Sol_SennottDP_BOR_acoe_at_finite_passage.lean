-- Prove2me | solution 1 for SennottDP.BOR.acoe_at_finite_passage
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T08:41:25.402895+00:00
-- url     : https://prove2.me/submissions/85375c88-f0f4-44b6-a34f-987e4c1a068d

import Mathlib
import Definitions.hex_1c.hex_42.Def_SennottDP_BOR_ChainMatrix
import Theorems.hex_be.hex_77.Thm_SennottDP_BOR_chain_bridges
import Theorems.hex_d4.hex_42.Thm_SennottDP_BOR_chain_first_passage
import Theorems.hex_6f.hex_51.Thm_SennottDP_BOR_limitFunction_le_passage_stationary

open scoped ENNReal NNReal
open Filter Topology

namespace SennottDP.BOR

open Classical

section Aux
variable {S : Type} [Countable S] {Act : Type} {M : SennottDP.Discounted.MDC S Act}
lemma stateProb_eq_pw (d : RandStationaryPolicy M) (i : S) (t : ℕ) (j : S) :
    stateProb d.toPolicy i t j = pw (kerG d ∅) t i j := (chain_bridges M d).1 i t j

lemma firstPassHit_eq_fh (d : RandStationaryPolicy M) (i : S) (G : Set S) (t : ℕ) (j : S) :
    firstPassHit d.toPolicy i G t j = fh d G i t j := (chain_bridges M d).2.1 i G t j

lemma expCost_eq_mc (d : RandStationaryPolicy M) (i : S) (t : ℕ) :
    expCost d.toPolicy i t = ∑' j, pw (kerG d ∅) t i j * cst d j := (chain_bridges M d).2.2.1 i t

lemma passageCost_eq_mc (d : RandStationaryPolicy M) (i : S) (G : Set S) :
    passageCost d.toPolicy i G = ∑' t, ∑' j, pw (kerG d G) t i j * cst d j :=
  (chain_bridges M d).2.2.2 i G

lemma hitProb_eq (d : RandStationaryPolicy M) (i : S) (G : Set S) :
    hitProb d.toPolicy i G = ∑' t, fp d G i t := (chain_first_passage M d).1 i G

lemma inR_of_sum_sv (d : RandStationaryPolicy M) (i : S) (G : Set S)
    (h : ∑' t, sv d G i t ≠ ⊤) : InR d.toPolicy i G := (chain_first_passage M d).2.1 i G h

lemma meanPassage_eq_sum_sv (d : RandStationaryPolicy M) (i : S) (G : Set S)
    (h1 : hitProb d.toPolicy i G = 1) : meanPassage d.toPolicy i G = ∑' t, sv d G i t := by
  by_cases hs : ∑' t, sv d G i t = ⊤
  · rw [hs]
    by_contra hne
    have hlt : meanPassage d.toPolicy i G < ⊤ := lt_top_iff_ne_top.2 hne
    have := (chain_first_passage M d).2.2 i G ⟨h1, hlt⟩
    rw [this, hs] at hlt; exact lt_irrefl _ hlt
  · exact (chain_first_passage M d).2.2 i G (inR_of_sum_sv d i G hs)

lemma sum_sv_ne_top_of_inR (d : RandStationaryPolicy M) (i : S) (G : Set S)
    (h : InR d.toPolicy i G) : ∑' t, sv d G i t ≠ ⊤ := by
  rw [← (chain_first_passage M d).2.2 i G h]; exact h.2.ne

lemma kerG_eq (d : RandStationaryPolicy M) (G : Set S) (k j : S) :
    kerG d G k j = if j ∈ G then 0 else kerG d ∅ k j := by
  simp [kerG]

lemma pw_succ_apply (p : S → S → ℝ≥0∞) (n : ℕ) (i j : S) :
    pw p (n+1) i j = ∑' k, pw p n i k * p k j := rfl

lemma tsum_pw_zero (p : S → S → ℝ≥0∞) (i : S) (g : S → ℝ≥0∞) :
    ∑' j, pw p 0 i j * g j = g i := by
  rw [tsum_eq_single i]
  · simp [pw]
  · intro j hj; simp [pw, Ne.symm hj]

lemma fh_succ (d : RandStationaryPolicy M) (G : Set S) (i : S) (t : ℕ) (j : S) :
    fh d G i (t+1) j = if j ∈ G then ∑' k, pw (kerG d G) t i k * kerG d ∅ k j else 0 := rfl

lemma fh_zero (d : RandStationaryPolicy M) (G : Set S) (i j : S) : fh d G i 0 j = 0 := rfl

lemma fh_eq_zero_of_not_mem (d : RandStationaryPolicy M) (G : Set S) (i : S) (t : ℕ) (j : S)
    (hj : j ∉ G) : fh d G i t j = 0 := by
  cases t with
  | zero => rfl
  | succ t => simp [fh_succ, hj]

/-- One step: mass that survives `t` steps either enters `G` at `t+1` or survives `t+1` steps. -/
lemma step_split (d : RandStationaryPolicy M) (G : Set S) (i : S) (t : ℕ) (w : S → ℝ≥0∞) :
    ∑' k, pw (kerG d G) t i k * ∑' j, kerG d ∅ k j * w j =
      ∑' j, fh d G i (t+1) j * w j + ∑' j, pw (kerG d G) (t+1) i j * w j := by
  have e : ∀ k, pw (kerG d G) t i k * ∑' j, kerG d ∅ k j * w j =
      ∑' j, (if j ∈ G then pw (kerG d G) t i k * kerG d ∅ k j * w j else 0) +
      ∑' j, pw (kerG d G) t i k * kerG d G k j * w j := by
    intro k
    rw [← ENNReal.tsum_add, ← ENNReal.tsum_mul_left]
    refine tsum_congr (fun j => ?_)
    rw [kerG_eq d G k j]
    by_cases hj : j ∈ G <;> simp [hj, mul_assoc]
  rw [tsum_congr e, ENNReal.tsum_add]
  congr 1
  · rw [ENNReal.tsum_comm]
    refine tsum_congr (fun j => ?_)
    rw [fh_succ]
    by_cases hj : j ∈ G
    · simp only [hj, if_true]
      rw [ENNReal.tsum_mul_right]
    · simp [hj]
  · rw [ENNReal.tsum_comm]
    refine tsum_congr (fun j => ?_)
    rw [pw_succ_apply, ENNReal.tsum_mul_right]

lemma firstPassProb_eq_fp (d : RandStationaryPolicy M) (i : S) (G : Set S) (t : ℕ) :
    firstPassProb d.toPolicy i G t = fp d G i t := by
  simp [firstPassProb, fp, firstPassHit_eq_fh]

lemma hitDist_eq (d : RandStationaryPolicy M) (i : S) (G : Set S) (j : S) :
    hitDist d.toPolicy i G j = ∑' t, fh d G i t j := by
  simp [hitDist, firstPassHit_eq_fh]

lemma passageCost_eq (d : RandStationaryPolicy M) (i : S) (G : Set S) :
    passageCost d.toPolicy i G = ∑' t, ∑' j, pw (kerG d G) t i j * cst d j :=
  passageCost_eq_mc d i G

lemma cst_toRand (e : StationaryPolicy M) (k : S) : cst e.toRand k = (M.C k (e.1 k) : ℝ≥0∞) := by
  unfold cst
  rw [Finset.sum_eq_single_of_mem (e.1 k) (e.2 k)]
  · simp [StationaryPolicy.toRand]
  · intro b _ hb; simp [StationaryPolicy.toRand, hb]

/-- Iterating `ψ + P w = J + w` along the chain killed at the first passage to `G`. -/
lemma iter_identity (d : RandStationaryPolicy M) (G : Set S) (ψ w : S → ℝ≥0∞) (Jn : ℝ≥0∞)
    (hid : ∀ k, ψ k + ∑' l, kerG d ∅ k l * w l = Jn + w k) (i : S) : ∀ n : ℕ,
    w i + Jn * ∑ t ∈ Finset.range n, sv d G i t =
      ∑ t ∈ Finset.range n, ∑' k, pw (kerG d G) t i k * ψ k +
      ∑ t ∈ Finset.range (n + 1), ∑' j, fh d G i t j * w j +
      ∑' k, pw (kerG d G) n i k * w k := by
  intro n
  induction n with
  | zero => simp [fh_zero, tsum_pw_zero]
  | succ n ih =>
    have hstep : Jn * sv d G i n + ∑' k, pw (kerG d G) n i k * w k =
        ∑' k, pw (kerG d G) n i k * ψ k + ∑' j, fh d G i (n+1) j * w j +
          ∑' k, pw (kerG d G) (n+1) i k * w k := by
      calc Jn * sv d G i n + ∑' k, pw (kerG d G) n i k * w k
          = ∑' k, pw (kerG d G) n i k * (Jn + w k) := by
            rw [sv, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
            exact tsum_congr (fun k => by ring)
        _ = ∑' k, pw (kerG d G) n i k * (ψ k + ∑' l, kerG d ∅ k l * w l) := by
            simp_rw [hid]
        _ = ∑' k, pw (kerG d G) n i k * ψ k +
              ∑' k, pw (kerG d G) n i k * ∑' l, kerG d ∅ k l * w l := by
            rw [← ENNReal.tsum_add]; exact tsum_congr (fun k => by ring)
        _ = _ := by rw [step_split, add_assoc]
    rw [Finset.sum_range_succ (fun t => sv d G i t) n, mul_add, ← add_assoc, ih]
    calc _ = ∑ t ∈ Finset.range n, ∑' k, pw (kerG d G) t i k * ψ k +
          ∑ t ∈ Finset.range (n + 1), ∑' j, fh d G i t j * w j +
          (Jn * sv d G i n + ∑' k, pw (kerG d G) n i k * w k) := by ring
      _ = _ := by rw [hstep]; simp only [Finset.sum_range_succ]; ring

lemma kerG_toRand (e : StationaryPolicy M) (i j : S) :
    kerG e.toRand ∅ i j = M.P i (e.1 i) j := by
  simp only [kerG, Set.mem_empty_iff_false, if_false]
  rw [tsum_eq_single (e.1 i)]
  · simp [StationaryPolicy.toRand]
  · intro a ha; simp [StationaryPolicy.toRand, ha]

lemma ofReal_split (x L : ℝ) (hL : 0 ≤ L) (hx : -L ≤ x) :
    ENNReal.ofReal (x + L) + ENNReal.ofReal (-x) = ENNReal.ofReal x + ENNReal.ofReal L := by
  rcases le_or_gt 0 x with h | h
  · rw [ENNReal.ofReal_of_nonpos (by linarith : -x ≤ 0), add_zero, ENNReal.ofReal_add h hL]
  · rw [ENNReal.ofReal_of_nonpos h.le, zero_add, ← ENNReal.ofReal_add (by linarith) (by linarith)]
    congr 1; ring

/-- The ingredients of `nextExp` for a function bounded below by `-L`. -/
lemma nextExp_parts (h : S → ℝ) (L : ℝ) (hL : 0 ≤ L) (hhL : ∀ j, -L ≤ h j) (p : S → ℝ≥0∞)
    (hp : ∑' j, p j = 1) :
    ∑' j, p j * ENNReal.ofReal (-h j) ≤ ENNReal.ofReal L ∧
    ∑' j, p j * ENNReal.ofReal (h j + L) + ∑' j, p j * ENNReal.ofReal (-h j) =
      ∑' j, p j * ENNReal.ofReal (h j) + ENNReal.ofReal L := by
  constructor
  · calc ∑' j, p j * ENNReal.ofReal (-h j) ≤ ∑' j, p j * ENNReal.ofReal L := by
          gcongr with j; linarith [hhL j]
      _ = ENNReal.ofReal L := by rw [ENNReal.tsum_mul_right, hp, one_mul]
  · rw [← ENNReal.tsum_add]
    calc ∑' j, (p j * ENNReal.ofReal (h j + L) + p j * ENNReal.ofReal (-h j))
        = ∑' j, (p j * ENNReal.ofReal (h j) + p j * ENNReal.ofReal L) := by
          refine tsum_congr (fun j => ?_)
          rw [← mul_add, ← mul_add, ofReal_split (h j) L hL (hhL j)]
      _ = _ := by rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, hp, one_mul]

lemma ereal_parts (c : ℝ≥0) (A B : ℝ≥0∞) (hB : B ≠ ⊤) (r : ℝ)
    (h : (c : EReal) + ((A : EReal) - (B : EReal)) ≤ (r : EReal)) :
    A ≠ ⊤ ∧ (c : ℝ) + (A.toReal - B.toReal) ≤ r := by
  have hA : A ≠ ⊤ := by
    intro hA
    rw [hA] at h
    have : ((⊤ : ℝ≥0∞) : EReal) - (B : EReal) = ⊤ := by
      rw [← EReal.coe_ennreal_toReal hB]; simp
    rw [this] at h
    have h2 : (c : EReal) + ⊤ = ⊤ := by
      rw [show (c : EReal) = ((c : ℝ) : EReal) from rfl]; exact EReal.coe_add_top _
    rw [h2] at h
    exact absurd h (by simp)
  refine ⟨hA, ?_⟩
  rw [← EReal.coe_ennreal_toReal hA, ← EReal.coe_ennreal_toReal hB,
    show (c : EReal) = ((c : ℝ) : EReal) from rfl, ← EReal.coe_sub, ← EReal.coe_add] at h
  exact EReal.coe_le_coe_iff.1 h

/-- The ACOI for `h` at the action of `e` gives the inequality `c + P g ≤ J + g` for `g = h + L`. -/
lemma acoi_enn (h : S → ℝ) (L J : ℝ) (hL : 0 ≤ L) (hhL : ∀ j, -L ≤ h j) (hJ0 : 0 ≤ J)
    (e : StationaryPolicy M) (i : S)
    (hacoi : (M.C i (e.1 i) : EReal) + nextExp M h i (e.1 i) ≤ ((J + h i : ℝ) : EReal)) :
    cst e.toRand i + ∑' j, kerG e.toRand ∅ i j * ENNReal.ofReal (h j + L) ≤
      ENNReal.ofReal J + ENNReal.ofReal (h i + L) := by
  have hp : ∑' j, M.P i (e.1 i) j = 1 := M.P_sum i (e.1 i) (e.2 i)
  obtain ⟨hBL, hkey⟩ := nextExp_parts h L hL hhL (M.P i (e.1 i)) hp
  set A := ∑' j, M.P i (e.1 i) j * ENNReal.ofReal (h j)
  set B := ∑' j, M.P i (e.1 i) j * ENNReal.ofReal (-h j)
  have hB : B ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hBL
  obtain ⟨hA, hr⟩ := ereal_parts (M.C i (e.1 i)) A B hB (J + h i) hacoi
  simp_rw [kerG_toRand, cst_toRand]
  set Pg := ∑' j, M.P i (e.1 i) j * ENNReal.ofReal (h j + L)
  have hPg : Pg ≠ ⊤ := by
    intro h0; rw [h0, top_add] at hkey; exact (ENNReal.add_ne_top.2 ⟨hA, ENNReal.ofReal_ne_top⟩) hkey.symm
  have hkeyR : Pg.toReal + B.toReal = A.toReal + L := by
    have := congrArg ENNReal.toReal hkey
    rwa [ENNReal.toReal_add hPg hB, ENNReal.toReal_add hA ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hL] at this
  rw [← ENNReal.toReal_le_toReal (ENNReal.add_ne_top.2 ⟨ENNReal.coe_ne_top, hPg⟩)
    (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩),
    ENNReal.toReal_add ENNReal.coe_ne_top hPg,
    ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hJ0, ENNReal.toReal_ofReal (by linarith [hhL i])]
  simp only [ENNReal.coe_toReal]
  linarith

/-- Conversely, equality `c + P g = J + g` at `i` is the ACOE equality at `i` for the action of `e`. -/
lemma acoe_of_enn_eq (h : S → ℝ) (L J : ℝ) (hL : 0 ≤ L) (hhL : ∀ j, -L ≤ h j) (hJ0 : 0 ≤ J)
    (e : StationaryPolicy M) (i : S)
    (hacoi : (M.C i (e.1 i) : EReal) + nextExp M h i (e.1 i) ≤ ((J + h i : ℝ) : EReal))
    (heq : cst e.toRand i + ∑' j, kerG e.toRand ∅ i j * ENNReal.ofReal (h j + L) =
      ENNReal.ofReal J + ENNReal.ofReal (h i + L)) :
    ((J + h i : ℝ) : EReal) = (M.C i (e.1 i) : EReal) + nextExp M h i (e.1 i) := by
  have hp : ∑' j, M.P i (e.1 i) j = 1 := M.P_sum i (e.1 i) (e.2 i)
  obtain ⟨hBL, hkey⟩ := nextExp_parts h L hL hhL (M.P i (e.1 i)) hp
  set A := ∑' j, M.P i (e.1 i) j * ENNReal.ofReal (h j)
  set B := ∑' j, M.P i (e.1 i) j * ENNReal.ofReal (-h j)
  have hB : B ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hBL
  obtain ⟨hA, -⟩ := ereal_parts (M.C i (e.1 i)) A B hB (J + h i) hacoi
  simp_rw [kerG_toRand, cst_toRand] at heq
  set Pg := ∑' j, M.P i (e.1 i) j * ENNReal.ofReal (h j + L)
  have hPg : Pg ≠ ⊤ := by
    intro h0; rw [h0, top_add] at hkey; exact (ENNReal.add_ne_top.2 ⟨hA, ENNReal.ofReal_ne_top⟩) hkey.symm
  have hkeyR : Pg.toReal + B.toReal = A.toReal + L := by
    have := congrArg ENNReal.toReal hkey
    rwa [ENNReal.toReal_add hPg hB, ENNReal.toReal_add hA ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hL] at this
  have heqR := congrArg ENNReal.toReal heq
  rw [ENNReal.toReal_add ENNReal.coe_ne_top hPg,
    ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hJ0, ENNReal.toReal_ofReal (by linarith [hhL i])] at heqR
  simp only [ENNReal.coe_toReal] at heqR
  unfold nextExp
  rw [← EReal.coe_ennreal_toReal hA, ← EReal.coe_ennreal_toReal hB,
    show (M.C i (e.1 i) : EReal) = ((M.C i (e.1 i) : ℝ) : EReal) from rfl, ← EReal.coe_sub,
    ← EReal.coe_add, EReal.coe_eq_coe_iff]
  linarith

/-- Iteration bound: `∑_{t<n} E[c(X_t); T > t] ≤ g(i) + J ∑_{t<n} P(T > t)`. -/
lemma cost_bound (d : RandStationaryPolicy M) (G : Set S) (c g : S → ℝ≥0∞) (Jn : ℝ≥0∞)
    (hacoi : ∀ k, c k + ∑' l, kerG d ∅ k l * g l ≤ Jn + g k) (i : S) (n : ℕ) :
    ∑ t ∈ Finset.range n, ∑' k, pw (kerG d G) t i k * c k ≤
      g i + Jn * ∑ t ∈ Finset.range n, sv d G i t := by
  set Φ : S → ℝ≥0∞ := fun k => (Jn + g k) - (c k + ∑' l, kerG d ∅ k l * g l)
  have hid : ∀ k, (c k + Φ k) + ∑' l, kerG d ∅ k l * g l = Jn + g k := by
    intro k
    rw [add_right_comm, add_tsub_cancel_of_le (hacoi k)]
  rw [iter_identity d G (fun k => c k + Φ k) g Jn hid i n]
  calc ∑ t ∈ Finset.range n, ∑' k, pw (kerG d G) t i k * c k
      ≤ ∑ t ∈ Finset.range n, ∑' k, pw (kerG d G) t i k * (c k + Φ k) := by
        gcongr with t k; exact le_self_add
    _ ≤ _ := by rw [add_assoc]; exact le_self_add

lemma cost_bound_tsum (d : RandStationaryPolicy M) (G : Set S) (c g : S → ℝ≥0∞) (Jn : ℝ≥0∞)
    (hacoi : ∀ k, c k + ∑' l, kerG d ∅ k l * g l ≤ Jn + g k) (i : S) :
    ∑' t, ∑' k, pw (kerG d G) t i k * c k ≤ g i + Jn * ∑' t, sv d G i t := by
  refine ENNReal.tsum_le_of_sum_range_le (fun n => (cost_bound d G c g Jn hacoi i n).trans ?_)
  gcongr; exact ENNReal.sum_le_tsum _

lemma passageCost_lt_of_inR (d : RandStationaryPolicy M) (c g : S → ℝ≥0∞) (Jn : ℝ≥0∞) (hJn : Jn ≠ ⊤)
    (hg : ∀ k, g k ≠ ⊤) (hcd : ∀ k, cst d k = c k)
    (hacoi : ∀ k, c k + ∑' l, kerG d ∅ k l * g l ≤ Jn + g k) (i : S) (G : Set S)
    (hR : InR d.toPolicy i G) : passageCost d.toPolicy i G < ⊤ := by
  rw [passageCost_eq]
  simp_rw [hcd]
  refine lt_of_le_of_lt (cost_bound_tsum d G c g Jn hacoi i) ?_
  exact ENNReal.add_lt_top.2 ⟨lt_top_iff_ne_top.2 (hg i),
    ENNReal.mul_lt_top (lt_top_iff_ne_top.2 hJn) (lt_top_iff_ne_top.2 (sum_sv_ne_top_of_inR d i G hR))⟩

lemma tsum_fin_support {G : Set S} (hG : G.Finite) (f : S → ℝ≥0∞) (hf : ∀ j, j ∉ G → f j = 0) :
    ∑' j, f j = ∑ j ∈ hG.toFinset, f j :=
  tsum_eq_sum (fun j hj => hf j (by simpa using hj))

/-- Lower bound from the ACOI iteration: `c_{iG} + Φ(i) + E[g(X_T)] ≤ g(i) + J m_{iG}`. -/
lemma lower_bound_iter (d : RandStationaryPolicy M) (G : Set S) (g : S → ℝ≥0∞) (Jn : ℝ≥0∞)
    (hac : ∀ k, cst d k + ∑' l, kerG d ∅ k l * g l ≤ Jn + g k) (i : S) :
    ∑' t, ∑' k, pw (kerG d G) t i k * cst d k + ∑' t, ∑' j, fh d G i t j * g j +
      ((Jn + g i) - (cst d i + ∑' l, kerG d ∅ i l * g l)) ≤ g i + Jn * ∑' t, sv d G i t := by
  set Φ : S → ℝ≥0∞ := fun k => (Jn + g k) - (cst d k + ∑' l, kerG d ∅ k l * g l)
  have hid : ∀ k, (cst d k + Φ k) + ∑' l, kerG d ∅ k l * g l = Jn + g k := by
    intro k
    rw [add_right_comm, add_tsub_cancel_of_le (hac k)]
  set a : ℕ → ℝ≥0∞ := fun t => ∑' k, pw (kerG d G) t i k * cst d k + ∑' j, fh d G i t j * g j +
    (if t = 0 then Φ i else 0)
  have hpart : ∀ n, ∑ t ∈ Finset.range n, a t ≤ g i + Jn * ∑' t, sv d G i t := by
    intro n
    cases n with
    | zero => simp
    | succ n =>
      have hI := iter_identity d G (fun k => cst d k + Φ k) g Jn hid i (n+1)
      calc ∑ t ∈ Finset.range (n+1), a t
          = ∑ t ∈ Finset.range (n+1), ∑' k, pw (kerG d G) t i k * cst d k +
            ∑ t ∈ Finset.range (n+1), ∑' j, fh d G i t j * g j + Φ i := by
            simp only [a, Finset.sum_add_distrib]
            congr 1
            rw [Finset.sum_ite_eq' (Finset.range (n+1)) 0]
            simp
        _ ≤ ∑ t ∈ Finset.range (n+1), ∑' k, pw (kerG d G) t i k * (cst d k + Φ k) +
            ∑ t ∈ Finset.range (n + 1 + 1), ∑' j, fh d G i t j * g j +
            ∑' k, pw (kerG d G) (n+1) i k * g k := by
            have h1 : ∑ t ∈ Finset.range (n+1), ∑' k, pw (kerG d G) t i k * cst d k + Φ i ≤
                ∑ t ∈ Finset.range (n+1), ∑' k, pw (kerG d G) t i k * (cst d k + Φ k) := by
              have e1 : ∑ t ∈ Finset.range (n+1), ∑' k, pw (kerG d G) t i k * (cst d k + Φ k) =
                  ∑ t ∈ Finset.range (n+1), ∑' k, pw (kerG d G) t i k * cst d k +
                  ∑ t ∈ Finset.range (n+1), ∑' k, pw (kerG d G) t i k * Φ k := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl (fun t _ => ?_)
                rw [← ENNReal.tsum_add]; exact tsum_congr (fun k => by ring)
              rw [e1]
              gcongr
              rw [Finset.sum_range_succ']
              simp only [tsum_pw_zero]
              exact le_add_self
            calc _ = (∑ t ∈ Finset.range (n+1), ∑' k, pw (kerG d G) t i k * cst d k + Φ i) +
                  ∑ t ∈ Finset.range (n+1), ∑' j, fh d G i t j * g j := by ring
              _ ≤ ∑ t ∈ Finset.range (n+1), ∑' k, pw (kerG d G) t i k * (cst d k + Φ k) +
                  ∑ t ∈ Finset.range (n + 1 + 1), ∑' j, fh d G i t j * g j := by
                  gcongr
                  exact Nat.le_succ _
              _ ≤ _ := le_self_add
        _ = g i + Jn * ∑ t ∈ Finset.range (n+1), sv d G i t := hI.symm
        _ ≤ _ := by gcongr; exact ENNReal.sum_le_tsum _
  have htsum := ENNReal.tsum_le_of_sum_range_le hpart
  have e2 : ∑' t, a t = ∑' t, ∑' k, pw (kerG d G) t i k * cst d k + ∑' t, ∑' j, fh d G i t j * g j +
      Φ i := by
    simp only [a]
    rw [ENNReal.tsum_add, ENNReal.tsum_add, tsum_ite_eq]
  rw [e2] at htsum
  exact htsum

/-- Theorem 7.4.3(i) for a finite set `G`: if `e` realizes the ACOI for the limit function `h`
and `e ∈ ℜ(i,G)` with `G` finite, then the ACOI is an equality at `i`. -/
theorem acoe_core (z : S) (Mf : S → ℝ) (hM2 : SEN2 M z Mf) (L : ℝ) (hL : 0 ≤ L) (J : ℝ)
    (hJ0 : 0 ≤ J)
    (hJ : ∀ i, Tendsto (fun α : ℝ => ENNReal.ofReal (1 - α) * valueFn M α i) (𝓝[<] 1)
      (𝓝 (ENNReal.ofReal J)))
    (h : S → ℝ) (hh : IsLimitFunction M z h) (hhL : ∀ j, -L ≤ h j) (e : StationaryPolicy M)
    (hacoi : ∀ k, (M.C k (e.1 k) : EReal) + nextExp M h k (e.1 k) ≤ ((J + h k : ℝ) : EReal))
    (i : S) (G : Set S) (hG : G.Finite) (hR : InR e.toPolicy i G) :
    ((J + h i : ℝ) : EReal) = (M.C i (e.1 i) : EReal) + nextExp M h i (e.1 i) := by
  set d := e.toRand
  set g : S → ℝ≥0∞ := fun k => ENNReal.ofReal (h k + L)
  set Jn := ENNReal.ofReal J
  have hac : ∀ k, cst d k + ∑' l, kerG d ∅ k l * g l ≤ Jn + g k :=
    fun k => acoi_enn h L J hL hhL hJ0 e k (hacoi k)
  have hg : ∀ k, g k ≠ ⊤ := fun k => ENNReal.ofReal_ne_top
  have hJn : Jn ≠ ⊤ := ENNReal.ofReal_ne_top
  have hR' : InR d.toPolicy i G := hR
  -- basic finite quantities
  set cE := passageCost d.toPolicy i G
  have hcE : cE ≠ ⊤ := (passageCost_lt_of_inR d (cst d) g Jn hJn hg (fun _ => rfl) hac i G hR').ne
  have hcE' : cE = ∑' t, ∑' k, pw (kerG d G) t i k * cst d k := passageCost_eq d i G
  set mE := ∑' t, sv d G i t
  have hmE : mE ≠ ⊤ := sum_sv_ne_top_of_inR d i G hR'
  have hhit : ∑' t, fp d G i t = 1 := by rw [← hitProb_eq]; exact hR'.1
  have hmean : ∑' t : ℕ, (t : ℝ≥0∞) * fp d G i t = mE := by
    rw [show mE = meanPassage d.toPolicy i G from (meanPassage_eq_sum_sv d i G hR'.1).symm,
      meanPassage, if_pos hR'.1]
    simp_rw [firstPassProb_eq_fp]
  set hd : S → ℝ≥0∞ := fun j => ∑' t, fh d G i t j
  have hd0 : ∀ j, j ∉ G → hd j = 0 := by
    intro j hj; simp [hd, fh_eq_zero_of_not_mem d G i _ j hj]
  have hdsum : ∑ j ∈ hG.toFinset, hd j = 1 := by
    rw [← tsum_fin_support hG hd hd0, ← hhit]
    simp only [hd, fp]
    exact ENNReal.tsum_comm
  have hdle : ∀ j, hd j ≠ ⊤ := by
    intro j
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    rw [← hdsum]
    by_cases hj : j ∈ G
    · exact Finset.single_le_sum (f := hd) (fun _ _ => zero_le) (hG.mem_toFinset.2 hj)
    · rw [hd0 j hj]; exact zero_le
  -- the lower bound, in real numbers
  set Φ := (Jn + g i) - (cst d i + ∑' l, kerG d ∅ i l * g l)
  have hLB := lower_bound_iter d G g Jn hac i
  have eg : ∑' t, ∑' j, fh d G i t j * g j = ∑ j ∈ hG.toFinset, hd j * g j := by
    rw [ENNReal.tsum_comm, tsum_fin_support hG (fun j => ∑' t, fh d G i t j * g j)]
    · exact Finset.sum_congr rfl (fun j _ => by simp only [hd, ENNReal.tsum_mul_right])
    · intro j hj; simp [fh_eq_zero_of_not_mem d G i _ j hj]
  rw [← hcE', eg] at hLB
  have hRHS : g i + Jn * mE ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hg i, ENNReal.mul_ne_top hJn hmE⟩
  have hΦ : Φ ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hJn, hg i⟩) tsub_le_self
  have hsumfin : ∑ j ∈ hG.toFinset, hd j * g j ≠ ⊤ :=
    ENNReal.sum_ne_top.2 (fun j _ => ENNReal.mul_ne_top (hdle j) (hg j))
  have hLBR : cE.toReal + (∑ j ∈ hG.toFinset, (hd j).toReal * (h j + L)) + Φ.toReal ≤
      (h i + L) + J * mE.toReal := by
    have := (ENNReal.toReal_le_toReal (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨hcE, hsumfin⟩, hΦ⟩)
      hRHS).2 hLB
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨hcE, hsumfin⟩) hΦ, ENNReal.toReal_add hcE hsumfin,
      ENNReal.toReal_add (hg i) (ENNReal.mul_ne_top hJn hmE), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by linarith [hhL i]), ENNReal.toReal_ofReal hJ0,
      ENNReal.toReal_sum (fun j _ => ENNReal.mul_ne_top (hdle j) (hg j))] at this
    have e4 : ∀ j, (hd j * g j).toReal = (hd j).toReal * (h j + L) := by
      intro j
      rw [ENNReal.toReal_mul]
      simp only [g]
      rw [ENNReal.toReal_ofReal (by linarith [hhL j])]
    rw [Finset.sum_congr rfl (fun j _ => e4 j)] at this
    exact this
  have hdR : ∑ j ∈ hG.toFinset, (hd j).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun j _ => hdle j), hdsum, ENNReal.toReal_one]
  have hLBR' : cE.toReal + (∑ j ∈ hG.toFinset, (hd j).toReal * h j) + Φ.toReal ≤
      h i + J * mE.toReal := by
    have e3 : ∑ j ∈ hG.toFinset, (hd j).toReal * (h j + L) =
        ∑ j ∈ hG.toFinset, (hd j).toReal * h j + L := by
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, hdR, one_mul]
    rw [e3] at hLBR
    linarith
  -- the upper bound
  have hUB : h i ≤ cE.toReal + (∑ j ∈ hG.toFinset, (hd j).toReal * h j) - J * mE.toReal := by
    have hU := limitFunction_le_passage_stationary M z Mf hM2 L hL J hJ0 hJ h hh hhL e hacoi i G hG hR
    have e0 : passageCost e.toPolicy i G = cE := rfl
    have e1 : meanPassage e.toPolicy i G = mE := meanPassage_eq_sum_sv d i G hR'.1
    have e2 : ∀ j, hitDist e.toPolicy i G j = hd j := fun j => hitDist_eq d i G j
    rw [e0, e1] at hU
    simp_rw [e2] at hU
    exact hU
  -- conclusion
  have hΦ0 : Φ = 0 := by
    have : Φ.toReal ≤ 0 := by linarith
    have h2 : Φ.toReal = 0 := le_antisymm this ENNReal.toReal_nonneg
    rcases (ENNReal.toReal_eq_zero_iff Φ).1 h2 with h3 | h3
    · exact h3
    · exact absurd h3 hΦ
  have heq : cst d i + ∑' l, kerG d ∅ i l * g l = Jn + g i :=
    le_antisymm (hac i) (tsub_eq_zero_iff_le.1 hΦ0)
  exact acoe_of_enn_eq h L J hL hhL hJ0 e i (hacoi i) heq

end Aux

end SennottDP.BOR

open SennottDP.BOR in
theorem solution {S Act : Type} [Countable S]
    (M : SennottDP.Discounted.MDC S Act) (z : S) (Mf : S → ℝ) (hM2 : SEN2 M z Mf) (L : ℝ)
    (hL : 0 ≤ L) (J : ℝ) (hJ0 : 0 ≤ J)
    (hJ : ∀ i, Tendsto (fun α : ℝ => ENNReal.ofReal (1 - α) * valueFn M α i) (𝓝[<] 1)
      (𝓝 (ENNReal.ofReal J)))
    (h : S → ℝ) (hh : IsLimitFunction M z h) (hhL : ∀ j, -L ≤ h j) (e : StationaryPolicy M)
    (hacoi : ∀ k, (M.C k (e.1 k) : EReal) + nextExp M h k (e.1 k) ≤ ((J + h k : ℝ) : EReal))
    (i : S) (G : Set S) (hG : G.Finite) (hR : InR e.toPolicy i G) :
    ((J + h i : ℝ) : EReal) = (M.C i (e.1 i) : EReal) + nextExp M h i (e.1 i) :=
  acoe_core z Mf hM2 L hL J hJ0 hJ h hh hhL e hacoi i G hG hR
