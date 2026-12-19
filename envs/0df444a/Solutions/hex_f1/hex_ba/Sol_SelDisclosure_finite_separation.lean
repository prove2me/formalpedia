-- Prove2me | solution 1 for SelDisclosure.finite_separation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:25:03.627325+00:00
-- url     : https://prove2.me/submissions/8bd5d00f-741d-4ee7-a20e-1cbb8bcb7d7d

import Mathlib
import Definitions.hex_9e.hex_6a.Def_SelDisclosure_IsTruthLeaning

open Filter Topology

namespace TLR
open SelDisclosure

variable {J : ℕ} {D : Type*} [Fintype D] [DecidableEq D]

lemma finWeight_nonneg (G : Game J D) {N : ℕ} {GN : ℕ → ℝ} (hGN : IsDataCountLaw N GN)
    (c : D → ℕ) (j : Fin J) : 0 ≤ finWeight G GN c j := by
  unfold finWeight
  have := hGN.1 (∑ d, c d)
  have := G.prior_nonneg j
  have : 0 ≤ ∏ d, G.f j d ^ c d := Finset.prod_nonneg fun d _ => pow_nonneg (G.f_nonneg j d) _
  positivity

lemma finPrior_nonneg (G : Game J D) {N : ℕ} {GN : ℕ → ℝ} (hGN : IsDataCountLaw N GN)
    (c : D → ℕ) : 0 ≤ finPrior G GN c :=
  Finset.sum_nonneg fun j _ => finWeight_nonneg G hGN c j

lemma finWeight_eq_zero (G : Game J D) {N : ℕ} {GN : ℕ → ℝ} (hGN : IsDataCountLaw N GN)
    {c : D → ℕ} (hq : finPrior G GN c = 0) (j : Fin J) : finWeight G GN c j = 0 :=
  (Finset.sum_eq_zero_iff_of_nonneg fun j _ => finWeight_nonneg G hGN c j).mp hq j
    (Finset.mem_univ j)

lemma mem_iff {N : ℕ} (hN : 1 ≤ N) (s c : D → ℕ) :
    (∀ d, (c d : ℝ) / N ≤ (s d : ℝ) / N) ↔ c ≤ s := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  constructor
  · intro h d
    have := h d
    rw [div_le_div_iff_of_pos_right hN'] at this
    exact_mod_cast this
  · intro h d
    rw [div_le_div_iff_of_pos_right hN']
    exact_mod_cast h d

lemma le_finTypeOutcome (G : Game J D) {N : ℕ} (hN : 1 ≤ N) (β : (D → ℕ) → Fin J → ℝ)
    {s c : D → ℕ} (hc : c ∈ countTypes D N) (hcs : c ≤ s) :
    postMean G β c ≤ finTypeOutcome G N β s := by
  unfold finTypeOutcome finOutcome
  apply le_csSup
  · apply Set.Finite.bddAbove
    apply Set.Finite.image
    exact (countTypes D N).finite_toSet.subset fun c hc => hc.1
  · exact ⟨c, ⟨hc, (mem_iff hN s c).mpr hcs⟩, rfl⟩

lemma finTypeOutcome_le (G : Game J D) {N : ℕ} (hN : 1 ≤ N) (β : (D → ℕ) → Fin J → ℝ)
    {s : D → ℕ} (hs : s ∈ countTypes D N) {a : ℝ}
    (h : ∀ c ∈ countTypes D N, c ≤ s → postMean G β c ≤ a) :
    finTypeOutcome G N β s ≤ a := by
  unfold finTypeOutcome finOutcome
  refine csSup_le ⟨_, s, ⟨hs, (mem_iff hN s s).mpr le_rfl⟩, rfl⟩ ?_
  rintro _ ⟨c, ⟨hc, hcs⟩, rfl⟩
  exact h c hc ((mem_iff hN s c).mp hcs)

lemma strat_le_one {N : ℕ} {σ : (D → ℕ) → (D → ℕ) → ℝ} (hσ : IsFinStrategy N σ)
    {c : D → ℕ} (hc : c ∈ countTypes D N) {m : D → ℕ} (hm : m ∈ countTypes D N) :
    σ c m ≤ 1 := by
  rw [← (hσ c hc).2.2]
  exact Finset.single_le_sum (fun m _ => (hσ c hc).1 m) hm

/-- HKP (13)–(14): a type that does not report its full dataset with probability one has
the message of its full dataset interpreted as coming from itself. -/
lemma off_belief (G : Game J D) {N : ℕ} {GN : ℕ → ℝ}
    {σ : (D → ℕ) → (D → ℕ) → ℝ} {β : (D → ℕ) → Fin J → ℝ} (hTL : IsTruthLeaning G N GN σ β)
    {s : D → ℕ} (hs : s ∈ countTypes D N) (hq : 0 < finPrior G GN s) (h1 : σ s s < 1)
    (j : Fin J) : β s j = finWeight G GN s j / finPrior G GN s := by
  obtain ⟨hPBE, ε, κ, σs, βs, hε, hκ, -, -, hpert, hσc, hβc⟩ := hTL
  have hstr := hPBE.1
  -- a message `r ≠ s` used by `s`
  obtain ⟨r, hr, hrs, hpos⟩ : ∃ r ∈ countTypes D N, r ≠ s ∧ 0 < σ s r := by
    by_contra hc
    push Not at hc
    have hsum := (hstr s hs).2.2
    rw [← Finset.add_sum_erase _ _ hs] at hsum
    have : ∑ m ∈ (countTypes D N).erase s, σ s m ≤ 0 :=
      Finset.sum_nonpos fun m hm => hc m (Finset.mem_of_mem_erase hm) (Finset.ne_of_mem_erase hm)
    linarith
  have hev : ∀ᶠ n in atTop, 0 < σs n s r := (hσc s hs r hr).eventually (lt_mem_nhds hpos)
  have hβ : ∀ᶠ n in atTop, βs n s j = finWeight G GN s j / finPrior G GN s := by
    filter_upwards [hev] with n hn
    obtain ⟨hstrat, -, hbayes, sn, hsn, hdec, hopt⟩ := hpert n
    have hrs_le : r ≤ s := (hstrat s hs).2.1 r hn.ne'
    have hsnr : sn s r ≠ 0 := by
      intro h0
      have := hdec s hs r
      rw [if_neg hrs, h0] at this
      simp at this; linarith
    have hopt_s := hopt s hs r hsnr s le_rfl
    rw [if_pos rfl, if_neg hrs] at hopt_s
    have hzero : ∀ t ∈ countTypes D N, t ≠ s → σs n t s = 0 := by
      intro t ht hts
      by_contra h0
      have hst : s ≤ t := (hstrat t ht).2.1 s h0
      have hsnt : sn t s ≠ 0 := by
        intro h0'
        apply h0
        rw [hdec t ht s, if_neg (Ne.symm hts), h0']; ring
      have hrt : r ≠ t := by
        rintro rfl
        exact hts (le_antisymm hst hrs_le).symm
      have := hopt t ht s hsnt r (hrs_le.trans hst)
      rw [if_neg hrt, if_neg (Ne.symm hts)] at this
      linarith [hε n s]
    have hss : 0 < σs n s s := by
      rw [hdec s hs s, if_pos rfl]
      have := (hsn s hs).1 s
      have := hκ n s
      nlinarith
    have hsum1 : ∑ c ∈ countTypes D N, finPrior G GN c * σs n c s =
        finPrior G GN s * σs n s s :=
      Finset.sum_eq_single_of_mem s hs fun t ht hts => by rw [hzero t ht hts, mul_zero]
    have hsum2 : ∑ c ∈ countTypes D N, finWeight G GN c j * σs n c s =
        finWeight G GN s j * σs n s s :=
      Finset.sum_eq_single_of_mem s hs fun t ht hts => by rw [hzero t ht hts, mul_zero]
    have hb := hbayes s hs (by rw [hsum1]; positivity) j
    rw [hsum1, hsum2] at hb
    field_simp
    nlinarith [hb]
  exact tendsto_nhds_unique (hβc s hs j) (tendsto_const_nhds.congr' (hβ.mono fun _ h => h.symm))


/-- HKP (13): if a type does not report its full dataset for sure, no other type sends it. -/
lemma off_unused (G : Game J D) {N : ℕ} {GN : ℕ → ℝ}
    {σ : (D → ℕ) → (D → ℕ) → ℝ} {β : (D → ℕ) → Fin J → ℝ} (hTL : IsTruthLeaning G N GN σ β)
    {s : D → ℕ} (hs : s ∈ countTypes D N) (h1 : σ s s < 1)
    {t : D → ℕ} (ht : t ∈ countTypes D N) (hts : t ≠ s) : σ t s = 0 := by
  obtain ⟨hPBE, ε, κ, σs, βs, hε, hκ, -, -, hpert, hσc, hβc⟩ := hTL
  have hstr := hPBE.1
  obtain ⟨r, hr, hrs, hpos⟩ : ∃ r ∈ countTypes D N, r ≠ s ∧ 0 < σ s r := by
    by_contra hc
    push Not at hc
    have hsum := (hstr s hs).2.2
    rw [← Finset.add_sum_erase _ _ hs] at hsum
    have : ∑ m ∈ (countTypes D N).erase s, σ s m ≤ 0 :=
      Finset.sum_nonpos fun m hm => hc m (Finset.mem_of_mem_erase hm) (Finset.ne_of_mem_erase hm)
    linarith
  have hev : ∀ᶠ n in atTop, 0 < σs n s r := (hσc s hs r hr).eventually (lt_mem_nhds hpos)
  have hz : ∀ᶠ n in atTop, σs n t s = 0 := by
    filter_upwards [hev] with n hn
    obtain ⟨hstrat, -, hbayes, sn, hsn, hdec, hopt⟩ := hpert n
    have hrs_le : r ≤ s := (hstrat s hs).2.1 r hn.ne'
    have hsnr : sn s r ≠ 0 := by
      intro h0
      have := hdec s hs r
      rw [if_neg hrs, h0] at this
      simp at this; linarith
    have hopt_s := hopt s hs r hsnr s le_rfl
    rw [if_pos rfl, if_neg hrs] at hopt_s
    by_contra h0
    have hst : s ≤ t := (hstrat t ht).2.1 s h0
    have hsnt : sn t s ≠ 0 := by
      intro h0'
      apply h0
      rw [hdec t ht s, if_neg (Ne.symm hts), h0']; ring
    have hrt : r ≠ t := by
      rintro rfl
      exact hts (le_antisymm hst hrs_le).symm
    have := hopt t ht s hsnt r (hrs_le.trans hst)
    rw [if_neg hrt, if_neg (Ne.symm hts)] at this
    linarith [hε n s]
  exact tendsto_nhds_unique (hσc t ht s hs) (tendsto_const_nhds.congr' (hz.mono fun _ h => h.symm))

lemma mem_of_le {N : ℕ} {m c : D → ℕ} (hc : c ∈ countTypes D N) (h : m ≤ c) :
    m ∈ countTypes D N := by
  simp only [countTypes, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hc ⊢
  exact ⟨fun d => lt_of_le_of_lt (h d) (hc.1 d),
    (Finset.sum_le_sum fun d _ => h d).trans hc.2⟩

section Pool
variable (G : Game J D) {N : ℕ} (hN : 1 ≤ N) {GN : ℕ → ℝ} (hGN : IsDataCountLaw N GN)
  {σ : (D → ℕ) → (D → ℕ) → ℝ} {β : (D → ℕ) → Fin J → ℝ} (hTL : IsTruthLeaning G N GN σ β)
include hN hGN hTL

/-- `W(c) = ∑_j w_j(c) θ_j`. -/
noncomputable def W (c : D → ℕ) : ℝ := ∑ j, finWeight G GN c j * G.θ j

/-- A sent message gives the sender its outcome. -/
lemma sent_outcome {c s : D → ℕ} (hc : c ∈ countTypes D N) (hcs : σ c s ≠ 0) :
    finTypeOutcome G N β c = postMean G β s := by
  have hPBE := hTL.1
  have hle : s ≤ c := (hPBE.1 c hc).2.1 s hcs
  exact le_antisymm (finTypeOutcome_le G hN β hc fun m _ hm => hPBE.2.2.2 c hc s hcs m hm)
    (le_finTypeOutcome G hN β (mem_of_le hc hle) hle)

/-- A pretender's value is at most the reward of the message it imitates. -/
lemma pretender {c s : D → ℕ} (hc : c ∈ countTypes D N) (hs : s ∈ countTypes D N)
    (hcs : σ c s ≠ 0) (hne : c ≠ s) :
    W G (GN := GN) c ≤ postMean G β s * finPrior G GN c := by
  have hPBE := hTL.1
  have hstr := hPBE.1
  rcases (finPrior_nonneg G hGN c).eq_or_lt with hq0 | hq0
  · have : ∀ j, finWeight G GN c j = 0 := finWeight_eq_zero G hGN hq0.symm
    simp [W, this, ← hq0]
  · have hpos : 0 < σ c s := lt_of_le_of_ne ((hstr c hc).1 s) (Ne.symm hcs)
    have hcc : σ c c < 1 := by
      have h2 := (hstr c hc).2.2
      rw [← Finset.add_sum_erase _ _ hc] at h2
      have := Finset.single_le_sum (f := fun m => σ c m)
        (fun m hm => (hstr c hc).1 m) (Finset.mem_erase.mpr ⟨Ne.symm hne, hs⟩)
      linarith
    have hv : postMean G β c * finPrior G GN c = W G (GN := GN) c := by
      unfold postMean W
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [off_belief G hTL hc hq0 hcc j]
      field_simp
    rw [← hv]
    have := hPBE.2.2.2 c hc s hcs c le_rfl
    nlinarith

/-- Bayes' rule at a message, in the form `∑_c σ(s|c) (W(c) − ρ(s) q(c)) = 0`. -/
lemma bayes_zero {s : D → ℕ} (hs : s ∈ countTypes D N) :
    ∑ c ∈ countTypes D N, σ c s * (W G (GN := GN) c - postMean G β s * finPrior G GN c) = 0 := by
  have hPBE := hTL.1
  have hstr := hPBE.1
  set T := ∑ c ∈ countTypes D N, finPrior G GN c * σ c s with hT
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun c hc =>
    mul_nonneg (finPrior_nonneg G hGN c) ((hstr c hc).1 s)
  rcases hT0.eq_or_lt with hT0 | hTpos
  · refine Finset.sum_eq_zero fun c hc => ?_
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun c hc =>
      mul_nonneg (finPrior_nonneg G hGN c) ((hstr c hc).1 s)).mp hT0.symm c hc
    rcases mul_eq_zero.mp h0 with hq | hσ
    · have : ∀ j, finWeight G GN c j = 0 := finWeight_eq_zero G hGN hq
      simp [W, this, hq]
    · simp [hσ]
  · have hb := hPBE.2.2.1 s hs hTpos
    have hVT : postMean G β s * T = ∑ c ∈ countTypes D N, σ c s * W G (GN := GN) c := by
      unfold postMean W
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_right_comm, hb j, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => by ring
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← hVT, hT, Finset.mul_sum]
    rw [sub_eq_zero]
    refine Finset.sum_congr rfl fun c _ => by ring

/-- Decomposition of a pool along the messages its members send. -/
lemma pool_decomp (P : Finset (D → ℕ)) (hP : P ⊆ countTypes D N) :
    ∑ c ∈ P, (W G (GN := GN) c - finTypeOutcome G N β c * finPrior G GN c) =
      ∑ s ∈ countTypes D N, ∑ c ∈ P,
        σ c s * (W G (GN := GN) c - postMean G β s * finPrior G GN c) := by
  have hstr := hTL.1.1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hc' := hP hc
  rw [← one_mul (W G c - _), ← (hstr c hc').2.2, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hcs : σ c s = 0
  · simp [hcs]
  · rw [sent_outcome G hN hGN hTL hc' hcs]

/-- Pools closed under the messages their members send are weakly improving. -/
lemma pool_up (P : Finset (D → ℕ)) (hP : P ⊆ countTypes D N)
    (hcl : ∀ c ∈ P, ∀ s, σ c s ≠ 0 → s ∈ P) :
    0 ≤ ∑ c ∈ P, (W G (GN := GN) c - finTypeOutcome G N β c * finPrior G GN c) := by
  have hstr := hTL.1.1
  rw [pool_decomp G hN hGN hTL P hP]
  refine Finset.sum_nonneg fun s hs => ?_
  by_cases hsP : s ∈ P
  · have hz := bayes_zero G hN hGN hTL hs
    rw [← Finset.sum_sdiff hP] at hz
    have : ∑ c ∈ countTypes D N \ P, σ c s * (W G (GN := GN) c - postMean G β s * finPrior G GN c)
        ≤ 0 := by
      refine Finset.sum_nonpos fun c hc => ?_
      rw [Finset.mem_sdiff] at hc
      by_cases hcs : σ c s = 0
      · simp [hcs]
      · have hne : c ≠ s := fun h => hc.2 (h ▸ hsP)
        have := pretender G hN hGN hTL hc.1 hs hcs hne
        exact mul_nonpos_of_nonneg_of_nonpos ((hstr c hc.1).1 s) (by linarith)
    linarith
  · refine le_of_eq (Finset.sum_eq_zero fun c hc => ?_).symm
    by_cases hcs : σ c s = 0
    · simp [hcs]
    · exact absurd (hcl c hc s hcs) hsP

/-- Pools that contain every sender of a message they send are weakly worsening. -/
lemma pool_down (P : Finset (D → ℕ)) (hP : P ⊆ countTypes D N)
    (hcl : ∀ c ∈ P, ∀ s, σ c s ≠ 0 → s ∈ P → ∀ c' ∈ countTypes D N, σ c' s ≠ 0 → c' ∈ P) :
    ∑ c ∈ P, (W G (GN := GN) c - finTypeOutcome G N β c * finPrior G GN c) ≤ 0 := by
  have hstr := hTL.1.1
  rw [pool_decomp G hN hGN hTL P hP]
  refine Finset.sum_nonpos fun s hs => ?_
  by_cases hsP : s ∈ P
  · by_cases hex : ∃ c ∈ P, σ c s ≠ 0
    · obtain ⟨c, hc, hcs⟩ := hex
      have hz := bayes_zero G hN hGN hTL hs
      rw [← Finset.sum_sdiff hP] at hz
      have : ∑ c ∈ countTypes D N \ P,
          σ c s * (W G (GN := GN) c - postMean G β s * finPrior G GN c) = 0 := by
        refine Finset.sum_eq_zero fun c' hc' => ?_
        rw [Finset.mem_sdiff] at hc'
        by_cases hcs' : σ c' s = 0
        · simp [hcs']
        · exact absurd (hcl c hc s hcs hsP c' hc'.1 hcs') hc'.2
      linarith
    · push Not at hex
      exact le_of_eq (Finset.sum_eq_zero fun c hc => by simp [hex c hc])
  · refine Finset.sum_nonpos fun c hc => ?_
    by_cases hcs : σ c s = 0
    · simp [hcs]
    · have hne : c ≠ s := fun h => hsP (h ▸ hc)
      have := pretender G hN hGN hTL (hP hc) hs hcs hne
      exact mul_nonpos_of_nonneg_of_nonpos ((hstr c (hP hc)).1 s) (by linarith)

end Pool

end TLR

open SelDisclosure Classical in
/-- Separation in truth-leaning equilibria of `𝒢_N`. -/
theorem solution {J : ℕ} {D : Type*} [Fintype D] [DecidableEq D] (G : Game J D) (N : ℕ)
    (hN : 1 ≤ N) (GN : ℕ → ℝ) (hGN : IsDataCountLaw N GN)
    (σ : (D → ℕ) → (D → ℕ) → ℝ) (β : (D → ℕ) → Fin J → ℝ)
    (hTL : IsTruthLeaning G N GN σ β) (v : ℝ) (M : Set (D → ℕ)) :
    v * ∑ c ∈ (countTypes D N).filter
        (fun c => v ≤ finTypeOutcome G N β c ∧ ¬ ∃ m ∈ M, m ≤ c), finPrior G GN c ≤
      ∑ c ∈ (countTypes D N).filter
        (fun c => v ≤ finTypeOutcome G N β c ∧ ¬ ∃ m ∈ M, m ≤ c),
        ∑ j, finWeight G GN c j * G.θ j ∧
    (0 < ∑ c ∈ (countTypes D N).filter
        (fun c => finTypeOutcome G N β c < v ∧ ∃ m ∈ M, m ≤ c), finPrior G GN c →
      ∑ c ∈ (countTypes D N).filter
        (fun c => finTypeOutcome G N β c < v ∧ ∃ m ∈ M, m ≤ c),
        ∑ j, finWeight G GN c j * G.θ j <
      v * ∑ c ∈ (countTypes D N).filter
        (fun c => finTypeOutcome G N β c < v ∧ ∃ m ∈ M, m ≤ c), finPrior G GN c) := by
  have hstr := hTL.1.1
  have hmono : ∀ {c s : D → ℕ}, c ∈ countTypes D N → σ c s ≠ 0 →
      s ∈ countTypes D N ∧ s ≤ c ∧ finTypeOutcome G N β c = postMean G β s ∧
        postMean G β s ≤ finTypeOutcome G N β s := by
    intro c s hc hcs
    have hle := (hstr c hc).2.1 s hcs
    have hs := TLR.mem_of_le hc hle
    exact ⟨hs, hle, TLR.sent_outcome G hN hGN hTL hc hcs, TLR.le_finTypeOutcome G hN β hs le_rfl⟩
  constructor
  · set P := (countTypes D N).filter
        (fun c => v ≤ finTypeOutcome G N β c ∧ ¬ ∃ m ∈ M, m ≤ c)
    have hP : P ⊆ countTypes D N := Finset.filter_subset _ _
    have h := TLR.pool_up G hN hGN hTL P hP (by
      intro c hc s hcs
      rw [Finset.mem_filter] at hc ⊢
      obtain ⟨hs, hle, he, hπ⟩ := hmono hc.1 hcs
      refine ⟨hs, by linarith [hc.2.1], ?_⟩
      rintro ⟨m, hm, hms⟩
      exact hc.2.2 ⟨m, hm, hms.trans hle⟩)
    unfold TLR.W at h
    rw [Finset.mul_sum]
    have : ∑ c ∈ P, v * finPrior G GN c ≤ ∑ c ∈ P, finTypeOutcome G N β c * finPrior G GN c :=
      Finset.sum_le_sum fun c hc => mul_le_mul_of_nonneg_right
        (Finset.mem_filter.mp hc).2.1 (TLR.finPrior_nonneg G hGN c)
    rw [Finset.sum_sub_distrib] at h
    linarith
  · intro hpos
    set P := (countTypes D N).filter
        (fun c => finTypeOutcome G N β c < v ∧ ∃ m ∈ M, m ≤ c)
    have hP : P ⊆ countTypes D N := Finset.filter_subset _ _
    have h := TLR.pool_down G hN hGN hTL P hP (by
      intro c hc s hcs hsP c' hc' hcs'
      rw [Finset.mem_filter] at hc hsP ⊢
      obtain ⟨-, hle', he', -⟩ := hmono hc' hcs'
      obtain ⟨-, -, he, -⟩ := hmono hc.1 hcs
      obtain ⟨m, hm, hms⟩ := hsP.2.2
      exact ⟨hc', by rw [he', ← he]; exact hc.2.1, m, hm, hms.trans hle'⟩)
    unfold TLR.W at h
    rw [Finset.sum_sub_distrib] at h
    rw [Finset.mul_sum]
    have hlt : ∑ c ∈ P, finTypeOutcome G N β c * finPrior G GN c < ∑ c ∈ P, v * finPrior G GN c := by
      have h0 : ∑ c ∈ P, (0:ℝ) < ∑ c ∈ P, finPrior G GN c := by simpa using hpos
      obtain ⟨c, hc, hqc⟩ := Finset.exists_lt_of_sum_lt h0
      apply Finset.sum_lt_sum
      · intro c hc
        exact mul_le_mul_of_nonneg_right (Finset.mem_filter.mp hc).2.1.le
          (TLR.finPrior_nonneg G hGN c)
      · exact ⟨c, hc, mul_lt_mul_of_pos_right (Finset.mem_filter.mp hc).2.1 (by simpa using hqc)⟩
    linarith
