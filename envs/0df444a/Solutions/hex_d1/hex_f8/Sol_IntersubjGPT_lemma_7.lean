-- Prove2me | solution 1 for IntersubjGPT.lemma_7
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:10:04.140169+00:00
-- url     : https://prove2.me/submissions/3c65dec3-8262-4d93-b1e3-4cd96e389f6a

import Mathlib
import Definitions.hex_b9.hex_97.Def_IntersubjGPT_Measurements
import Definitions.hex_78.hex_63.Def_IntersubjGPT_GPTSystem
import Theorems.hex_97.hex_ca.Thm_IntersubjGPT_proposition_1

open IntersubjGPT

namespace L7

section Part1

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

open Classical in
/-- Extension by zero of a function on `S`. -/
noncomputable def extz (S : Set E) (f : S → ℝ) : E → ℝ :=
  fun x => if h : x ∈ S then f ⟨x, h⟩ else 0

lemma extz_apply (S : Set E) (f : S → ℝ) (s : S) : extz S f s = f s := by
  simp [extz, s.2]

lemma isAffineOn_comb {S : Set E} {f : S → ℝ} (hf : IsAffineOn S f) {x y : E} (hx : x ∈ S)
    (hy : y ∈ S) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hxy : a • x + b • y ∈ S) :
    f ⟨a • x + b • y, hxy⟩ = a * f ⟨x, hx⟩ + b * f ⟨y, hy⟩ := by
  have hb' : b = 1 - a := by linarith
  subst hb'
  exact hf ⟨x, hx⟩ ⟨y, hy⟩ ⟨_, hxy⟩ a ha (by linarith) rfl

lemma extz_comb {S : Set E} (hS : Convex ℝ S) {f : S → ℝ} (hf : IsAffineOn S f) {x y : E}
    (hx : x ∈ S) (hy : y ∈ S) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    extz S f (a • x + b • y) = a • extz S f x + b • extz S f y := by
  have hxy := hS hx hy ha hb hab
  simp only [extz, dif_pos hxy, dif_pos hx, dif_pos hy, smul_eq_mul]
  exact isAffineOn_comb hf hx hy ha hb hab hxy

lemma convexOn_extz {S : Set E} (hS : Convex ℝ S) {f : S → ℝ} (hf : IsAffineOn S f) :
    ConvexOn ℝ S (extz S f) :=
  ⟨hS, fun _ hx _ hy _ _ ha hb hab => (extz_comb hS hf hx hy ha hb hab).le⟩

lemma concaveOn_extz {S : Set E} (hS : Convex ℝ S) {f : S → ℝ} (hf : IsAffineOn S f) :
    ConcaveOn ℝ S (extz S f) :=
  ⟨hS, fun _ hx _ hy _ _ ha hb hab => (extz_comb hS hf hx hy ha hb hab).ge⟩

/-- Jensen's equality for an affine function on a convex set. -/
lemma affine_sum {S : Set E} (hS : Convex ℝ S) {f : S → ℝ} (hf : IsAffineOn S f)
    {ι : Type*} (t : Finset ι) (w : ι → ℝ) (p : ι → S) (hw0 : ∀ i ∈ t, 0 ≤ w i)
    (hw1 : ∑ i ∈ t, w i = 1) (r : S) (hr : (r : E) = ∑ i ∈ t, w i • (p i : E)) :
    f r = ∑ i ∈ t, w i * f (p i) := by
  have h1 := (convexOn_extz hS hf).map_sum_le hw0 hw1 (p := fun i => (p i : E))
    (fun i _ => (p i).2)
  have h2 := (concaveOn_extz hS hf).le_map_sum hw0 hw1 (p := fun i => (p i : E))
    (fun i _ => (p i).2)
  rw [← hr, extz_apply] at h1 h2
  simp only [extz_apply, smul_eq_mul] at h1 h2
  linarith

/-- An affine function on a convex set respects every affine combination of points of the set
whose value lies in the set. -/
lemma affine_rep {S : Set E} (hS : Convex ℝ S) {f : S → ℝ} (hf : IsAffineOn S f)
    {ι : Type*} [Fintype ι] (p : ι → S) (w : ι → ℝ) (hw1 : ∑ i, w i = 1) (r : S)
    (hr : (r : E) = ∑ i, w i • (p i : E)) : f r = ∑ i, w i * f (p i) := by
  classical
  have hne : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hw1
  set m : ℝ := (Fintype.card ι : ℝ) with hm
  have hmpos : 0 < m := by
    rw [hm]; exact_mod_cast Fintype.card_pos
  set W : ℝ := ∑ i, |w i| with hW
  have hW0 : 0 ≤ W := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  have hden : 0 < 1 + m * W := by positivity
  set ε : ℝ := 1 / (1 + m * W) with hε
  have hεpos : 0 < ε := by positivity
  have hkey : ε * (1 + m * W) = 1 := by rw [hε]; field_simp
  have hεle : ε ≤ 1 := by nlinarith [mul_nonneg hmpos.le hW0]
  set c : ι → ℝ := fun i => (1 - ε) / m + ε * w i with hc
  have hc0 : ∀ i, 0 ≤ c i := by
    intro i
    have h1 : -W ≤ w i := by
      have h2 := Finset.single_le_sum (f := fun i => |w i|) (fun i _ => abs_nonneg (w i))
        (Finset.mem_univ i)
      have h3 := neg_abs_le (w i)
      linarith
    have h4 : (1 - ε) / m = ε * W := by
      field_simp
      linarith
    show 0 ≤ (1 - ε) / m + ε * w i
    rw [h4]
    nlinarith
  have hc1 : ∑ i, c i = 1 := by
    simp only [hc, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum, hw1]
    rw [← hm]
    field_simp
    ring
  set b : E := ∑ i, (1 / m) • (p i : E) with hbdef
  have hsum1 : ∑ _i : ι, (1 / m) = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← hm]; field_simp
  have hb : b ∈ S := hS.sum_mem (fun i _ => by positivity) hsum1 (fun i _ => (p i).2)
  set q : E := ∑ i, c i • (p i : E) with hqdef
  have hq : q ∈ S := hS.sum_mem (fun i _ => hc0 i) hc1 (fun i _ => (p i).2)
  have hqeq : q = ε • (r : E) + (1 - ε) • b := by
    rw [hqdef, hbdef, hr, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [smul_smul, smul_smul, ← add_smul]
    congr 1
    simp only [hc]
    ring
  have e1 : f ⟨q, hq⟩ = ∑ i, c i * f (p i) :=
    affine_sum hS hf _ c p (fun i _ => hc0 i) hc1 _ rfl
  have e2 : f ⟨b, hb⟩ = ∑ i, (1 / m) * f (p i) :=
    affine_sum hS hf _ _ p (fun i _ => by positivity) hsum1 _ rfl
  have e3 : f ⟨q, hq⟩ = ε * f r + (1 - ε) * f ⟨b, hb⟩ :=
    hf r ⟨b, hb⟩ ⟨q, hq⟩ ε hεpos.le hεle hqeq
  have e4 : ∑ i, c i * f (p i) = (1 - ε) / m * ∑ i, f (p i) + ε * ∑ i, w i * f (p i) := by
    simp only [hc, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    ring
  have e5 : ∑ i, (1 / m) * f (p i) = (1 / m) * ∑ i, f (p i) := by
    rw [Finset.mul_sum]
  rw [e1, e4, e2, e5] at e3
  have : ε * f r = ε * ∑ i, w i * f (p i) := by
    have h6 : (1 - ε) / m * ∑ i, f (p i) = (1 - ε) * (1 / m * ∑ i, f (p i)) := by ring
    linarith
  exact mul_left_cancel₀ hεpos.ne' this

end Part1

section Coord

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Barycentric coordinates on the affine span of `S`, given by finitely many points of `S`. -/
lemma exists_coords (S : Set E) :
    ∃ (n : ℕ) (p : Fin n → S) (L : Fin n → E →ᵃ[ℝ] ℝ),
      (∀ s ∈ S, ∑ i, L i s = 1 ∧ s = ∑ i, L i s • (p i : E)) ∧
      (∀ i j, L i (p j) = if i = j then 1 else 0) ∧
      Module.finrank ℝ (vectorSpan ℝ S) ≤ n := by
  classical
  obtain ⟨t, hts, hspan, hind⟩ := exists_affineIndependent ℝ E S
  obtain ⟨t', htt', hind', hspan'⟩ := exists_subset_affineIndependent_affineSpan_eq_top hind
  let b : AffineBasis t' ℝ E := ⟨fun x => (x : E), hind', by simpa using hspan'⟩
  have htfin : t.Finite := finite_set_of_fin_dim_affineIndependent ℝ hind
  haveI : Fintype t := htfin.fintype
  let eqv := Fintype.equivFin t
  let n := Fintype.card t
  let p : Fin n → S := fun j => ⟨((eqv.symm j : t) : E), hts (eqv.symm j).2⟩
  let L : Fin n → E →ᵃ[ℝ] ℝ := fun i => b.coord ⟨eqv.symm i, htt' (eqv.symm i).2⟩
  have hLp : ∀ i j, L i (p j) = if i = j then 1 else 0 := by
    intro i j
    have e : L i (p j) = b.coord ⟨eqv.symm i, htt' (eqv.symm i).2⟩
        (b ⟨eqv.symm j, htt' (eqv.symm j).2⟩) := rfl
    rw [e]
    split_ifs with h
    · subst h
      exact b.coord_apply_eq _
    · refine b.coord_apply_ne ?_
      intro h'
      apply h
      have h'' : ((eqv.symm i : t) : E) = ((eqv.symm j : t) : E) :=
        congrArg (fun z : t' => (z : E)) h'
      exact eqv.symm.injective (Subtype.ext h'')
  have hrange : Set.range (fun j => (p j : E)) = t := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩
      exact (eqv.symm j).2
    · intro hx
      exact ⟨eqv ⟨x, hx⟩, by simp [p]⟩
  have hfr : Module.finrank ℝ (vectorSpan ℝ S) ≤ n := by
    have hvs : vectorSpan ℝ S = vectorSpan ℝ (Set.range (fun j => (p j : E))) := by
      rw [hrange, ← direction_affineSpan, ← direction_affineSpan, hspan]
    rw [hvs]
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · have : Set.range (fun j => (p j : E)) = ∅ := by
        rw [Set.range_eq_empty_iff]
        exact ⟨fun j => absurd j.2 (by omega)⟩
      rw [this, vectorSpan_empty, finrank_bot]
      exact Nat.zero_le _
    · exact (finrank_vectorSpan_range_le ℝ (fun j => (p j : E)) (n := n - 1)
        (by simp; omega)).trans (Nat.sub_le _ _)
  refine ⟨n, p, L, ?_, hLp, hfr⟩
  intro s hs
  have hs' : s ∈ affineSpan ℝ (Set.range (fun j => (p j : E))) := by
    rw [hrange, hspan]
    exact subset_affineSpan ℝ S hs
  obtain ⟨w, hw1, hw⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hs'
  have hLs : ∀ i, L i s = w i := by
    intro i
    have h1 := Finset.map_affineCombination Finset.univ (fun j => (p j : E)) w hw1 (L i)
    rw [← hw] at h1
    rw [h1, Finset.affineCombination_eq_linear_combination Finset.univ _ w hw1]
    simp [hLp]
  have hLs' : (fun i => L i s) = w := funext hLs
  refine ⟨by rw [hLs', hw1], ?_⟩
  simp only [hLs]
  conv_lhs => rw [hw]
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1]

end Coord


section Affine

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

lemma isAffineOn_const' (S : Set E) (c : ℝ) : IsAffineOn S (fun _ => c) := by
  intro s t r θ _ _ _; ring

lemma isAffineOn_one (S : Set E) : IsAffineOn S (1 : S → ℝ) := by
  intro s t r θ _ _ _; simp

lemma aff_add {S : Set E} {f g : S → ℝ} (hf : IsAffineOn S f) (hg : IsAffineOn S g) :
    IsAffineOn S (f + g) := by
  intro s t r θ h0 h1 hr
  simp only [Pi.add_apply, hf s t r θ h0 h1 hr, hg s t r θ h0 h1 hr]; ring

lemma aff_smul {S : Set E} {f : S → ℝ} (hf : IsAffineOn S f) (k : ℝ) :
    IsAffineOn S (k • f) := by
  intro s t r θ h0 h1 hr
  simp only [Pi.smul_apply, smul_eq_mul, hf s t r θ h0 h1 hr]; ring

lemma aff_sub {S : Set E} {f g : S → ℝ} (hf : IsAffineOn S f) (hg : IsAffineOn S g) :
    IsAffineOn S (f - g) := by
  intro s t r θ h0 h1 hr
  simp only [Pi.sub_apply, hf s t r θ h0 h1 hr, hg s t r θ h0 h1 hr]; ring

/-- Indecomposability (up to scaling): every nonnegative affine function below a multiple
of `f` is a multiple of `f`. -/
def Indec (S : Set E) (f : S → ℝ) : Prop :=
  ∀ c : S → ℝ, IsAffineOn S c → 0 ≤ c → ∀ k : ℝ, c ≤ k • f → ∃ t : ℝ, c = t • f

lemma Indec.smul {S : Set E} {f : S → ℝ} (hf : Indec S f) {m : ℝ} (hm : 0 < m) :
    Indec S (m • f) := by
  intro c hc hc0 k hck
  obtain ⟨t, ht⟩ := hf c hc hc0 (k * m) (by rw [mul_smul]; exact hck)
  refine ⟨t / m, ?_⟩
  rw [ht, smul_smul, div_mul_cancel₀ t hm.ne']

end Affine

section Base

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

lemma rep {S : Set E} (hS : Convex ℝ S) {n : ℕ} {p : Fin n → S} {L : Fin n → E →ᵃ[ℝ] ℝ}
    (hL : ∀ s ∈ S, ∑ i, L i s = 1 ∧ s = ∑ i, L i s • (p i : E))
    {f : S → ℝ} (hf : IsAffineOn S f) (s : S) : f s = ∑ i, L i s * f (p i) :=
  affine_rep hS hf p (fun i => L i s) (hL s s.2).1 s (hL s s.2).2

lemma eq_zero_of_sig {S : Set E} (hS : Convex ℝ S) {n : ℕ} {p : Fin n → S}
    {L : Fin n → E →ᵃ[ℝ] ℝ} (hL : ∀ s ∈ S, ∑ i, L i s = 1 ∧ s = ∑ i, L i s • (p i : E))
    {f : S → ℝ} (hf : IsAffineOn S f) (hf0 : 0 ≤ f) (hsig : ∑ i, f (p i) = 0) : f = 0 := by
  have h : ∀ i, f (p i) = 0 := fun i =>
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hf0 (p j))).1 hsig i (Finset.mem_univ i)
  funext s
  rw [rep hS hL hf s]
  simp [h]

/-- The base of the cone of nonnegative affine functions. -/
def Bset (S : Set E) {n : ℕ} (p : Fin n → S) : Set (S → ℝ) :=
  {f | IsAffineOn S f ∧ 0 ≤ f ∧ ∑ i, f (p i) = 1}

lemma Bset_convex (S : Set E) {n : ℕ} (p : Fin n → S) : Convex ℝ (Bset S p) := by
  intro f hf g hg a b ha hb hab
  refine ⟨aff_add (aff_smul hf.1 a) (aff_smul hg.1 b), ?_, ?_⟩
  · intro s
    have h1 := hf.2.1 s
    have h2 := hg.2.1 s
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1 h2 ⊢
    positivity
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hf.2.2, hg.2.2]
    linarith

lemma isClosed_isAffineOn (S : Set E) : IsClosed {f : S → ℝ | IsAffineOn S f} := by
  simp only [IsAffineOn, Set.ofPred_forall]
  refine isClosed_iInter fun s => isClosed_iInter fun t => isClosed_iInter fun r =>
    isClosed_iInter fun θ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => ?_
  exact isClosed_eq (continuous_apply r)
    ((continuous_const.mul (continuous_apply s)).add (continuous_const.mul (continuous_apply t)))

lemma Bset_compact {S : Set E} (hS : Convex ℝ S) {n : ℕ} {p : Fin n → S}
    {L : Fin n → E →ᵃ[ℝ] ℝ} (hL : ∀ s ∈ S, ∑ i, L i s = 1 ∧ s = ∑ i, L i s • (p i : E)) :
    IsCompact (Bset S p) := by
  have hsub : Bset S p ⊆
      Set.pi Set.univ (fun s : S => Set.Icc (-(∑ i, |L i s|)) (∑ i, |L i s|)) := by
    intro f hf s _
    have hrep := rep hS hL hf.1 s
    have hb : ∀ i, 0 ≤ f (p i) ∧ f (p i) ≤ 1 := by
      intro i
      refine ⟨hf.2.1 (p i), ?_⟩
      have := Finset.single_le_sum (f := fun j => f (p j)) (fun j _ => hf.2.1 (p j))
        (Finset.mem_univ i)
      rw [hf.2.2] at this
      exact this
    have habs : |f s| ≤ ∑ i, |L i s| := by
      rw [hrep]
      calc |∑ i, L i s * f (p i)| ≤ ∑ i, |L i s * f (p i)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i, |L i s| := Finset.sum_le_sum (fun i _ => by
            rw [abs_mul]
            have h := hb i
            calc |L i s| * |f (p i)| ≤ |L i s| * 1 := by
                  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
                  rw [abs_of_nonneg h.1]; exact h.2
              _ = |L i s| := mul_one _)
    exact abs_le.1 habs
  have h2 : IsClosed {f : S → ℝ | 0 ≤ f} := by
    have : {f : S → ℝ | 0 ≤ f} = ⋂ s, {f | 0 ≤ f s} := by
      ext f; simp [Pi.le_def]
    rw [this]
    exact isClosed_iInter fun s => isClosed_le continuous_const (continuous_apply s)
  have h3 : IsClosed {f : S → ℝ | ∑ i, f (p i) = 1} :=
    isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply _) continuous_const
  have hclosed : IsClosed (Bset S p) := by
    have : Bset S p = {f | IsAffineOn S f} ∩ {f | 0 ≤ f} ∩ {f | ∑ i, f (p i) = 1} := by
      ext f; simp [Bset, and_assoc]
    rw [this]
    exact ((isClosed_isAffineOn S).inter h2).inter h3
  exact (isCompact_univ_pi (fun s => isCompact_Icc)).of_isClosed_subset hclosed hsub

lemma indec_of_extreme {S : Set E} (hS : Convex ℝ S) {n : ℕ} {p : Fin n → S}
    {L : Fin n → E →ᵃ[ℝ] ℝ} (hL : ∀ s ∈ S, ∑ i, L i s = 1 ∧ s = ∑ i, L i s • (p i : E))
    {e : S → ℝ} (he : e ∈ (Bset S p).extremePoints ℝ)
    {c : S → ℝ} (hc : IsAffineOn S c) (hc0 : 0 ≤ c) (hce : c ≤ e) : ∃ t : ℝ, c = t • e := by
  obtain ⟨heB, hext⟩ := mem_extremePoints.1 he
  set α := ∑ i, c (p i) with hα
  have hα0 : 0 ≤ α := Finset.sum_nonneg (fun i _ => hc0 (p i))
  have hα1 : α ≤ 1 := by rw [← heB.2.2]; exact Finset.sum_le_sum (fun i _ => hce (p i))
  have hd : IsAffineOn S (e - c) := aff_sub heB.1 hc
  have hd0 : 0 ≤ e - c := sub_nonneg.2 hce
  have hdsig : ∑ i, (e - c) (p i) = 1 - α := by
    simp only [Pi.sub_apply, Finset.sum_sub_distrib, heB.2.2, hα]
  rcases eq_or_lt_of_le hα0 with h0 | h0
  · refine ⟨0, ?_⟩
    rw [eq_zero_of_sig hS hL hc hc0 h0.symm, zero_smul]
  rcases eq_or_lt_of_le hα1 with h1 | h1
  · refine ⟨1, ?_⟩
    have := eq_zero_of_sig hS hL hd hd0 (by rw [hdsig, h1]; ring)
    rw [one_smul]
    exact (sub_eq_zero.1 this).symm
  · have hx1 : α⁻¹ • c ∈ Bset S p := by
      refine ⟨aff_smul hc _, ?_, ?_⟩
      · intro s
        have := hc0 s
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
        positivity
      · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, ← hα]
        field_simp
    have hx2 : (1 - α)⁻¹ • (e - c) ∈ Bset S p := by
      have h1' : 0 < 1 - α := by linarith
      refine ⟨aff_smul hd _, ?_, ?_⟩
      · intro s
        have := hd0 s
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
        positivity
      · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
        rw [hdsig]
        field_simp
    have hseg : e ∈ openSegment ℝ (α⁻¹ • c) ((1 - α)⁻¹ • (e - c)) := by
      refine ⟨α, 1 - α, h0, by linarith, by ring, ?_⟩
      have h1' : (1 - α) ≠ 0 := by linarith
      rw [smul_smul, smul_smul, mul_inv_cancel₀ h0.ne', mul_inv_cancel₀ h1', one_smul, one_smul]
      abel
    have := (hext _ hx1 _ hx2 hseg).1
    refine ⟨α, ?_⟩
    rw [← this, smul_smul, mul_inv_cancel₀ h0.ne', one_smul]

lemma indec_ext {S : Set E} (hS : Convex ℝ S) {n : ℕ} {p : Fin n → S}
    {L : Fin n → E →ᵃ[ℝ] ℝ} (hL : ∀ s ∈ S, ∑ i, L i s = 1 ∧ s = ∑ i, L i s • (p i : E))
    {e : S → ℝ} (he : e ∈ (Bset S p).extremePoints ℝ) : Indec S e := by
  intro c hc hc0 k hck
  have he0 : 0 ≤ e := (mem_extremePoints.1 he).1.2.1
  by_cases hk : k ≤ 0
  · refine ⟨0, ?_⟩
    funext s
    have h1 := hck s
    have h2 := hc0 s
    have h3 := he0 s
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, zero_smul] at h1 h2 h3 ⊢
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hk h3]
  · push_neg at hk
    obtain ⟨t, ht⟩ := indec_of_extreme hS hL he (aff_smul hc k⁻¹)
      (by
        intro s
        have := hc0 s
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
        positivity)
      (by
        intro s
        have := hck s
        simp only [Pi.smul_apply, smul_eq_mul] at this ⊢
        rw [inv_mul_le_iff₀ hk]
        exact this)
    refine ⟨k * t, ?_⟩
    have : c = k • (k⁻¹ • c) := by rw [smul_smul, mul_inv_cancel₀ hk.ne', one_smul]
    rw [this, ht, smul_smul]

end Base

section Meas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

lemma not_sharp_two {S : Set E} {a : S → ℝ} (ha : a ∈ effects S) (s0 : S) (has : a s0 = 1)
    {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    ¬ IsSharp (effects S) 1 ![k • a, 1 - k • a] := by
  intro h
  have hm0 : 0 < min k (1 - k) := lt_min hk0 (by linarith)
  have hmk : min k (1 - k) ≤ k := min_le_left _ _
  have hm1 : min k (1 - k) ≤ 1 - k := min_le_right _ _
  have hc : min k (1 - k) • a ∈ effects S := by
    refine ⟨aff_smul ha.1 _, ?_, ?_⟩
    · intro s
      have := ha.2.1 s
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
      positivity
    · intro s
      have h1 := ha.2.1 s
      have h2 := ha.2.2 s
      simp only [Pi.smul_apply, smul_eq_mul, Pi.one_apply, Pi.zero_apply] at h1 h2 ⊢
      nlinarith
  have hle1 : min k (1 - k) • a ≤ ![k • a, 1 - k • a] 0 := by
    intro s
    have h1 := ha.2.1 s
    simp only [Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1 ⊢
    nlinarith
  have hle2 : min k (1 - k) • a ≤ ![k • a, 1 - k • a] 1 := by
    intro s
    have h1 := ha.2.1 s
    have h2 := ha.2.2 s
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul,
      Pi.sub_apply, Pi.one_apply, Pi.zero_apply] at h1 h2 ⊢
    nlinarith
  have := h 0 1 (by decide) _ hc hle1 hle2 s0
  simp only [Pi.smul_apply, smul_eq_mul, has, mul_one, sub_self, Pi.one_apply, zero_mul] at this
  linarith


end Meas

section Main

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem classical_of_pairs (Sys : GPTSystem E) (hne : (Sys.S).Nonempty) {n : ℕ}
    (p : Fin n → Sys.S) (L : Fin n → E →ᵃ[ℝ] ℝ)
    (hL : ∀ s ∈ Sys.S, ∑ i, L i s = 1 ∧ s = ∑ i, L i s • (p i : E))
    (hP : ∀ e ∈ (Bset Sys.S p).extremePoints ℝ, ∀ e' ∈ (Bset Sys.S p).extremePoints ℝ, e ≠ e' →
      ∀ x x' : Sys.S, (∀ y, e y ≤ e x) → (∀ y, e' y ≤ e' x') →
        ∀ s, (e x)⁻¹ * e s + (e' x')⁻¹ * e' s ≤ 1) :
    IsClassical Sys.S := by
  classical
  have hS := Sys.convex
  set B := Bset Sys.S p with hBdef
  set T := B.extremePoints ℝ with hTdef
  have hBc : IsCompact B := Bset_compact hS hL
  have hBcv : Convex ℝ B := Bset_convex Sys.S p
  have hKM : closure (convexHull ℝ T) = B := closure_convexHull_extremePoints hBc hBcv
  -- maximisers of affine functions
  have hmax : ∀ f : Sys.S → ℝ, ∃ x : Sys.S, IsAffineOn Sys.S f → ∀ y, f y ≤ f x := by
    intro f
    by_cases hf : IsAffineOn Sys.S f
    · have hcont : ContinuousOn (fun z => ∑ i, L i z * f (p i)) Sys.S :=
        (continuous_finsetSum _ (fun i _ =>
          (AffineMap.continuous_of_finiteDimensional (L i)).mul continuous_const)).continuousOn
      obtain ⟨x, hxS, hx⟩ := Sys.isCompact.exists_isMaxOn hne hcont
      refine ⟨⟨x, hxS⟩, fun _ y => ?_⟩
      rw [rep hS hL hf y, rep hS hL hf ⟨x, hxS⟩]
      exact isMaxOn_iff.1 hx y y.2
    · exact ⟨⟨hne.some, hne.some_mem⟩, fun h => absurd h hf⟩
  choose sOf hsOf using hmax
  set M : (Sys.S → ℝ) → ℝ := fun f => f (sOf f) with hMdef
  set a : (Sys.S → ℝ) → (Sys.S → ℝ) := fun f => (M f)⁻¹ • f with hadef
  have hMpos : ∀ e ∈ B, 0 < M e := by
    intro e he
    obtain ⟨i, hi⟩ : ∃ i, 0 < e (p i) := by
      by_contra h
      push_neg at h
      have : ∑ i, e (p i) ≤ 0 := Finset.sum_nonpos (fun i _ => h i)
      linarith [he.2.2]
    exact lt_of_lt_of_le hi (hsOf e he.1 (p i))
  have ha_eff : ∀ e ∈ B, a e ∈ effects Sys.S := by
    intro e he
    have hM := hMpos e he
    refine ⟨aff_smul he.1 _, ?_, ?_⟩
    · intro s
      have := he.2.1 s
      simp only [hadef, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
      positivity
    · intro s
      have := hsOf e he.1 s
      simp only [hadef, Pi.smul_apply, smul_eq_mul, Pi.one_apply]
      rw [inv_mul_le_iff₀ hM, mul_one]
      exact this
  have ha_one : ∀ e ∈ B, a e (sOf e) = 1 := by
    intro e he
    have hM := hMpos e he
    simp only [hadef, Pi.smul_apply, smul_eq_mul]
    exact inv_mul_cancel₀ hM.ne'
  have hTB : ∀ e ∈ T, e ∈ B := fun e he => (mem_extremePoints.1 he).1
  have hpair : ∀ e ∈ T, ∀ e' ∈ T, e ≠ e' → ∀ s, a e s + a e' s ≤ 1 := by
    intro e he e' he' hne' s
    have h := hP e he e' he' hne' (sOf e) (sOf e') (hsOf e (hTB e he).1)
      (hsOf e' (hTB e' he').1) s
    simpa only [hadef, hMdef, Pi.smul_apply, smul_eq_mul] using h
  have hdelta : ∀ e ∈ T, ∀ e' ∈ T, e ≠ e' → a e (sOf e') = 0 := by
    intro e he e' he' hne'
    have h1 := hpair e he e' he' hne' (sOf e')
    rw [ha_one e' (hTB e' he')] at h1
    have h2 := (ha_eff e (hTB e he)).2.1 (sOf e')
    simp only [Pi.zero_apply] at h2
    linarith
  -- affine independence of the states `sOf e`
  have hind : AffineIndependent ℝ (fun e : T => (sOf e.1 : E)) := by
    intro t w hw0 hwv j hj
    rw [Finset.weightedVSub_eq_linear_combination t hw0] at hwv
    have hcoord : ∀ i, ∑ e ∈ t, w e * L i (sOf e.1) = 0 := by
      intro i
      have h1 : (L i).linear (∑ e ∈ t, w e • (sOf e.1 : E)) = 0 := by rw [hwv, map_zero]
      rw [map_sum] at h1
      simp only [map_smul, smul_eq_mul] at h1
      have h2 : ∀ v : E, (L i).linear v = L i v - L i 0 := by
        intro v
        have := (L i).linearMap_vsub v 0
        simpa using this
      simp only [h2, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw0, zero_mul,
        sub_zero] at h1
      exact h1
    have h3 : ∑ e ∈ t, w e * a j.1 (sOf e.1) = w j := by
      rw [Finset.sum_eq_single j]
      · rw [ha_one j.1 (hTB j.1 j.2), mul_one]
      · intro e _ hej
        rw [hdelta j.1 j.2 e.1 e.2 (fun h => hej (Subtype.ext h).symm), mul_zero]
      · intro hjt
        exact absurd hj hjt
    have h4 : ∑ e ∈ t, w e * a j.1 (sOf e.1) = 0 := by
      have h5 : ∀ e : T, a j.1 (sOf e.1) = ∑ i, L i (sOf e.1) * a j.1 (p i) :=
        fun e => rep hS hL (ha_eff j.1 (hTB j.1 j.2)).1 (sOf e.1)
      simp_rw [h5, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro i _
      have h6 : ∑ e ∈ t, w e * (L i (sOf e.1) * a j.1 (p i)) =
          (∑ e ∈ t, w e * L i (sOf e.1)) * a j.1 (p i) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun e _ => ?_)
        ring
      rw [h6, hcoord i, zero_mul]
    linarith
  have hTfin : T.Finite := Set.finite_coe_iff.1 (finite_of_fin_dim_affineIndependent ℝ hind)
  have hconv : convexHull ℝ T = B := by
    have : IsClosed (convexHull ℝ T) := (Set.Finite.isCompact_convexHull (𝕜 := ℝ) hTfin).isClosed
    rw [← hKM, this.closure_eq]
  set F := hTfin.toFinset with hFdef
  have hFT : ∀ e, e ∈ F ↔ e ∈ T := fun e => hTfin.mem_toFinset
  -- decomposition of nonnegative affine functions
  have hdec : ∀ f : Sys.S → ℝ, IsAffineOn Sys.S f → 0 ≤ f →
      ∀ s, f s = ∑ e ∈ F, f (sOf e) * a e s := by
    intro f hf hf0 s
    by_cases hsig : ∑ i, f (p i) = 0
    · have hz := eq_zero_of_sig hS hL hf hf0 hsig
      subst hz
      simp
    · set σ := ∑ i, f (p i) with hσ
      have hσpos : 0 < σ :=
        lt_of_le_of_ne (Finset.sum_nonneg fun i _ => hf0 (p i)) (Ne.symm hsig)
      have hf' : σ⁻¹ • f ∈ B := by
        refine ⟨aff_smul hf _, ?_, ?_⟩
        · intro s
          have := hf0 s
          simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
          positivity
        · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, ← hσ]
          exact inv_mul_cancel₀ hσpos.ne'
      rw [← hconv, ← hTfin.coe_toFinset] at hf'
      obtain ⟨c, hc0, hc1, hcf⟩ := Finset.mem_convexHull'.1 hf'
      have hes : ∀ e ∈ F, ∀ s, e s = M e * a e s := by
        intro e he s
        have hM := hMpos e (hTB e ((hFT e).1 he))
        simp only [hadef, Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hM.ne',
          one_mul]
      have hfeq : ∀ s, f s = ∑ e ∈ F, σ * c e * M e * a e s := by
        intro s
        have h1 := congrFun hcf s
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1
        have h2 : f s = σ * ∑ e ∈ F, c e * e s := by
          rw [h1, ← mul_assoc, mul_inv_cancel₀ hσpos.ne', one_mul]
        rw [h2, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun e he => ?_)
        rw [hes e he s]
        ring
      have hval : ∀ e' ∈ F, f (sOf e') = σ * c e' * M e' := by
        intro e' he'
        rw [hfeq, Finset.sum_eq_single e']
        · rw [ha_one e' (hTB e' ((hFT e').1 he')), mul_one]
        · intro e he hne'
          rw [hdelta e ((hFT e).1 he) e' ((hFT e').1 he') hne', mul_zero]
        · intro h
          exact absurd he' h
      rw [hfeq s]
      refine Finset.sum_congr rfl (fun e he => ?_)
      rw [hval e he]
  have hsum1 : ∀ s, ∑ e ∈ F, a e s = 1 := by
    intro s
    have := hdec 1 (isAffineOn_one _) (fun _ => zero_le_one) s
    simp only [Pi.one_apply, one_mul] at this
    exact this.symm
  -- conclusion
  haveI : Fintype T := hTfin.fintype
  let eqv := Fintype.equivFin T
  refine ⟨Fintype.card T, fun k => (sOf (eqv.symm k).1 : E), ?_, ?_⟩
  · exact hind.comp_embedding eqv.symm.toEmbedding
  · apply Set.Subset.antisymm
    · intro x hx
      set s : Sys.S := ⟨x, hx⟩ with hsdef
      set s' : E := ∑ e ∈ F, a e s • (sOf e : E) with hs'def
      have hw0 : ∀ e ∈ F, 0 ≤ a e s := fun e he =>
        (ha_eff e (hTB e ((hFT e).1 he))).2.1 s
      have hs'S : s' ∈ Sys.S :=
        hS.sum_mem hw0 (hsum1 s) (fun e _ => (sOf e).2)
      have hss' : s = ⟨s', hs'S⟩ := by
        by_contra hne'
        obtain ⟨eff, heff, hneq⟩ := Sys.separated _ _ hne'
        apply hneq
        rw [hdec eff heff.1 heff.2.1 s,
          affine_sum hS heff.1 F (fun e => a e s) sOf hw0 (hsum1 s) ⟨s', hs'S⟩ rfl]
        exact Finset.sum_congr rfl (fun e _ => mul_comm _ _)
      have hxs : x = s' := congrArg Subtype.val hss'
      rw [hxs]
      refine (convex_convexHull ℝ _).sum_mem hw0 (hsum1 s) (fun e he => ?_)
      apply subset_convexHull
      exact ⟨eqv ⟨e, (hFT e).1 he⟩, by simp⟩
    · apply convexHull_min _ hS
      rintro _ ⟨k, rfl⟩
      exact (sOf _).2

end Main

section Extra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

lemma aff_fsumF {S : Set E} {ι : Type*} (s : Finset ι) (f : ι → S → ℝ)
    (hf : ∀ i ∈ s, IsAffineOn S (f i)) : IsAffineOn S (∑ i ∈ s, f i) := by
  intro x y z θ h0 h1 hz
  simp only [Finset.sum_apply]
  rw [Finset.sum_congr rfl (fun i hi => hf i hi x y z θ h0 h1 hz), Finset.sum_add_distrib,
    Finset.mul_sum, Finset.mul_sum]

lemma isAffineOn_affineMap (S : Set E) (L : E →ᵃ[ℝ] ℝ) : IsAffineOn S (fun s => L s) := by
  intro s t r θ h0 h1 hr
  simp only [hr]
  have e1 : θ • (s : E) + (1 - θ) • (t : E) = AffineMap.lineMap (t : E) (s : E) θ := by
    rw [AffineMap.lineMap_apply_module]; abel
  rw [e1, AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
  simp only [smul_eq_mul]
  ring

lemma exists_max_aff (Sys : GPTSystem E) (hne : (Sys.S).Nonempty) {n : ℕ} {p : Fin n → Sys.S}
    {L : Fin n → E →ᵃ[ℝ] ℝ} (hL : ∀ s ∈ Sys.S, ∑ i, L i s = 1 ∧ s = ∑ i, L i s • (p i : E))
    {f : Sys.S → ℝ} (hf : IsAffineOn Sys.S f) : ∃ x : Sys.S, ∀ y, f y ≤ f x := by
  have hcont : ContinuousOn (fun z => ∑ i, L i z * f (p i)) Sys.S :=
    (continuous_finsetSum _ (fun i _ =>
      (AffineMap.continuous_of_finiteDimensional (L i)).mul continuous_const)).continuousOn
  obtain ⟨x, hxS, hx⟩ := Sys.isCompact.exists_isMaxOn hne hcont
  refine ⟨⟨x, hxS⟩, fun y => ?_⟩
  rw [rep Sys.convex hL hf y, rep Sys.convex hL hf ⟨x, hxS⟩]
  exact isMaxOn_iff.1 hx y y.2

/-- If the base of the effect cone has at most `n` extreme points (`n` = the dimension of the
space of affine functions), the normalised indecomposable effects are pairwise orthogonal. -/
lemma pairs_of_card (Sys : GPTSystem E) (hne : (Sys.S).Nonempty) {n : ℕ} (p : Fin n → Sys.S)
    (L : Fin n → E →ᵃ[ℝ] ℝ) (hL : ∀ s ∈ Sys.S, ∑ i, L i s = 1 ∧ s = ∑ i, L i s • (p i : E))
    (hLp : ∀ i j, L i (p j) = if i = j then 1 else 0)
    (hfin : ((Bset Sys.S p).extremePoints ℝ).Finite) (hcard : hfin.toFinset.card ≤ n) :
    ∀ e ∈ (Bset Sys.S p).extremePoints ℝ, ∀ e' ∈ (Bset Sys.S p).extremePoints ℝ, e ≠ e' →
      ∀ x x' : Sys.S, (∀ y, e y ≤ e x) → (∀ y, e' y ≤ e' x') →
        ∀ s, (e x)⁻¹ * e s + (e' x')⁻¹ * e' s ≤ 1 := by
  classical
  have hS := Sys.convex
  set B := Bset Sys.S p with hBdef
  set T := B.extremePoints ℝ with hTdef
  set F := hfin.toFinset with hFdef
  have hFT : ∀ e, e ∈ F ↔ e ∈ T := fun e => hfin.mem_toFinset
  have hTB : ∀ e ∈ T, e ∈ B := fun e he => (mem_extremePoints.1 he).1
  have hFB : ∀ e ∈ F, e ∈ B := fun e he => hTB e ((hFT e).1 he)
  have hBc : IsCompact B := Bset_compact hS hL
  have hBcv : Convex ℝ B := Bset_convex Sys.S p
  have hKM : closure (convexHull ℝ T) = B := closure_convexHull_extremePoints hBc hBcv
  have hconv : convexHull ℝ T = B := by
    have : IsClosed (convexHull ℝ T) :=
      (Set.Finite.isCompact_convexHull (𝕜 := ℝ) hfin).isClosed
    rw [← hKM, this.closure_eq]
  have hnn : ∀ e ∈ F, ∀ s, 0 ≤ e s := fun e he s => (hFB e he).2.1 s
  -- decomposition of nonnegative affine functions
  have hdec : ∀ f : Sys.S → ℝ, IsAffineOn Sys.S f → 0 ≤ f →
      ∃ c : (Sys.S → ℝ) → ℝ, (∀ e ∈ F, 0 ≤ c e) ∧ ∀ s, f s = ∑ e ∈ F, c e * e s := by
    intro f hf hf0
    by_cases hsig : ∑ i, f (p i) = 0
    · refine ⟨0, fun _ _ => le_rfl, fun s => ?_⟩
      rw [eq_zero_of_sig hS hL hf hf0 hsig]
      simp
    · set σ := ∑ i, f (p i) with hσ
      have hσpos : 0 < σ :=
        lt_of_le_of_ne (Finset.sum_nonneg fun i _ => hf0 (p i)) (Ne.symm hsig)
      have hf' : σ⁻¹ • f ∈ B := by
        refine ⟨aff_smul hf _, ?_, ?_⟩
        · intro s
          have := hf0 s
          simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
          positivity
        · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, ← hσ]
          exact inv_mul_cancel₀ hσpos.ne'
      rw [← hconv, ← hfin.coe_toFinset] at hf'
      obtain ⟨w, hw0, hw1, hwf⟩ := Finset.mem_convexHull'.1 hf'
      refine ⟨fun e => σ * w e, fun e he => mul_nonneg hσpos.le (hw0 e he), fun s => ?_⟩
      have h1 := congrFun hwf s
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1
      have h2 : f s = σ * ∑ e ∈ F, w e * e s := by
        rw [h1, ← mul_assoc, mul_inv_cancel₀ hσpos.ne', one_mul]
      rw [h2, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun e _ => ?_)
      ring
  -- coordinates of affine functions
  let Φ : (Sys.S → ℝ) →ₗ[ℝ] (Fin n → ℝ) := LinearMap.pi (fun i => LinearMap.proj (p i))
  have hΦ : ∀ f i, Φ f i = f (p i) := fun f i => rfl
  let bF : F → (Fin n → ℝ) := fun e => Φ e.1
  have hmem_span : ∀ w : (Sys.S → ℝ) → ℝ,
      (∑ e ∈ F, w e • Φ e) ∈ Submodule.span ℝ (Set.range bF) := by
    intro w
    exact Submodule.sum_mem _ (fun e he =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨e, he⟩, rfl⟩))
  obtain ⟨c1, hc10, hc1⟩ := hdec 1 (isAffineOn_one _) (fun _ => zero_le_one)
  have hc1' : ∀ s, ∑ e ∈ F, c1 e * e s = 1 := fun s => by
    have := hc1 s
    simp only [Pi.one_apply] at this
    exact this.symm
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range bF) := by
    intro v _
    have hbasis : ∀ j, (fun k => if j = k then (1 : ℝ) else 0) ∈
        Submodule.span ℝ (Set.range bF) := by
      intro j
      set fj : Sys.S → ℝ := fun s => L j s with hfj
      have hfj_aff : IsAffineOn Sys.S fj := isAffineOn_affineMap _ _
      obtain ⟨x0, hx0⟩ := exists_max_aff Sys hne hL (aff_smul hfj_aff (-1))
      set K := fj x0 with hKdef
      have hK : ∀ s, K ≤ fj s := by
        intro s
        have := hx0 s
        simp only [Pi.smul_apply, smul_eq_mul] at this
        linarith
      obtain ⟨c, hc0, hc⟩ := hdec (fj - K • 1)
        (aff_sub hfj_aff (aff_smul (isAffineOn_one _) K)) (fun s => by
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one,
            Pi.zero_apply]
          linarith [hK s])
      have hfun : fj = ∑ e ∈ F, (c e + K * c1 e) • e := by
        funext s
        have h1 := hc s
        have h2 := hc1' s
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one] at h1
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
        have h3 : ∑ e ∈ F, K * c1 e * e s = K * ∑ e ∈ F, c1 e * e s := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun e _ => by ring)
        rw [← h1, h3, h2]
        ring
      have hsingle : (fun k => if j = k then (1 : ℝ) else 0) = Φ fj := by
        ext i
        rw [hΦ]
        simp only [hfj]
        rw [hLp j i]
      rw [hsingle, hfun, map_sum]
      simp only [map_smul]
      exact hmem_span (fun e => c e + K * c1 e)
    rw [pi_eq_sum_univ v]
    exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (hbasis j))
  have hli : LinearIndependent ℝ bF :=
    linearIndependent_of_top_le_span_of_card_le_finrank hspan (by
      rw [Module.finrank_fin_fun, Fintype.card_coe]
      exact hcard)
  have hcoef : ∀ w : (Sys.S → ℝ) → ℝ, (∀ s, ∑ e ∈ F, w e * e s = 0) → ∀ e ∈ F, w e = 0 := by
    intro w hw e he
    have h1 : ∑ x : F, w x.1 • bF x = 0 := by
      ext i
      simp only [bF, hΦ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [Finset.sum_coe_sort F (fun e => w e * e (p i))]
      exact hw (p i)
    exact (linearIndependent_iff'.1 hli) Finset.univ (fun x => w x.1) h1 ⟨e, he⟩
      (Finset.mem_univ _)
  -- for each extreme point, a state where all the other extreme points vanish
  have hclaim : ∀ i ∈ F, ∃ si : Sys.S, ∀ e ∈ F, e ≠ i → e si = 0 := by
    intro i hi
    set g : Sys.S → ℝ := ∑ e ∈ F.erase i, e with hgdef
    have hg : IsAffineOn Sys.S g :=
      aff_fsumF _ _ (fun e he => (hFB e (Finset.mem_of_mem_erase he)).1)
    have hgs : ∀ s, g s = ∑ e ∈ F, e s - i s := fun s => by
      rw [hgdef, Finset.sum_apply, Finset.sum_erase_eq_sub hi]
    have hgs' : ∀ s, g s = ∑ e ∈ F.erase i, e s := fun s => by
      rw [hgdef, Finset.sum_apply]
    obtain ⟨s0, hs0⟩ := exists_max_aff Sys hne hL (aff_smul hg (-1))
    have hmin : ∀ s, g s0 ≤ g s := by
      intro s
      have := hs0 s
      simp only [Pi.smul_apply, smul_eq_mul] at this
      linarith
    have hg0 : 0 ≤ g s0 := by
      rw [hgs']
      exact Finset.sum_nonneg (fun e he => hnn e (Finset.mem_of_mem_erase he) s0)
    rcases eq_or_lt_of_le hg0 with hz | hpos
    · refine ⟨s0, fun e he hei => ?_⟩
      rw [hgs'] at hz
      exact (Finset.sum_eq_zero_iff_of_nonneg
        (fun e he => hnn e (Finset.mem_of_mem_erase he) s0)).1 hz.symm e
        (Finset.mem_erase.2 ⟨hei, he⟩)
    · exfalso
      set δ := g s0 with hδ
      obtain ⟨d, hd0, hd⟩ := hdec (g - δ • 1) (aff_sub hg (aff_smul (isAffineOn_one _) δ))
        (fun s => by
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one,
            Pi.zero_apply]
          linarith [hmin s])
      have hw : ∀ s, ∑ e ∈ F, ((1 - if e = i then 1 else 0) - δ * c1 e - d e) * e s = 0 := by
        intro s
        have h1 := hd s
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one] at h1
        have h2 := hc1' s
        rw [hgs] at h1
        have h3 : ∑ e ∈ F, ((1 - if e = i then 1 else 0) - δ * c1 e - d e) * e s =
            (∑ e ∈ F, e s - i s) - δ * ∑ e ∈ F, c1 e * e s - ∑ e ∈ F, d e * e s := by
          simp only [sub_mul, Finset.sum_sub_distrib, one_mul, ite_mul, zero_mul,
            Finset.sum_ite_eq', if_pos hi, Finset.mul_sum, mul_assoc]
        rw [h3, h2]
        linarith
      have h4 := hcoef _ hw i hi
      rw [if_pos rfl] at h4
      have h8 : δ * c1 i = 0 := by linarith [mul_nonneg hpos.le (hc10 i hi), hd0 i hi]
      have hc1i : c1 i = 0 := by
        rcases mul_eq_zero.1 h8 with h | h
        · linarith
        · exact h
      obtain ⟨xi, hxi⟩ := exists_max_aff Sys hne hL (hFB i hi).1
      set Mi := i xi with hMi
      obtain ⟨d', hd'0, hd'⟩ := hdec (Mi • 1 - i)
        (aff_sub (aff_smul (isAffineOn_one _) Mi) (hFB i hi).1)
        (fun s => by
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one,
            Pi.zero_apply]
          linarith [hxi s])
      have hw' : ∀ s, ∑ e ∈ F, (Mi * c1 e - (if e = i then 1 else 0) - d' e) * e s = 0 := by
        intro s
        have h1 := hd' s
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one] at h1
        have h2 := hc1' s
        have h3 : ∑ e ∈ F, (Mi * c1 e - (if e = i then 1 else 0) - d' e) * e s =
            Mi * ∑ e ∈ F, c1 e * e s - i s - ∑ e ∈ F, d' e * e s := by
          simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
            Finset.sum_ite_eq', if_pos hi, Finset.mul_sum, mul_assoc]
        rw [h3, h2]
        linarith
      have h7 := hcoef _ hw' i hi
      rw [if_pos rfl] at h7
      rw [hc1i, mul_zero] at h7
      linarith [hd'0 i hi]
  -- conclusion
  have key : ∀ f ∈ F, ∀ xf : Sys.S, (∀ y, f y ≤ f xf) → (f xf)⁻¹ = c1 f := by
    intro f hf xf hxf
    obtain ⟨sf, hsf⟩ := hclaim f hf
    have h1 : c1 f * f sf = 1 := by
      have := hc1' sf
      rwa [Finset.sum_eq_single f (fun g hg hgf => by rw [hsf g hg hgf, mul_zero])
        (fun h => absurd hf h)] at this
    have hle : ∀ y, c1 f * f y ≤ 1 := by
      intro y
      have h2 : c1 f * f y ≤ ∑ g ∈ F, c1 g * g y :=
        Finset.single_le_sum (f := fun g => c1 g * g y)
          (fun g hg => mul_nonneg (hc10 g hg) (hnn g hg y)) hf
      linarith [hc1' y]
    have h3 := hxf sf
    have h4 := hle xf
    have hcf : 0 ≤ c1 f := hc10 f hf
    have h5 : c1 f * f xf = 1 := le_antisymm h4 (by nlinarith [mul_le_mul_of_nonneg_left h3 hcf])
    exact inv_eq_of_mul_eq_one_left h5
  intro e he e' he' hne x x' hx hx' s
  have heF := (hFT e).2 he
  have he'F := (hFT e').2 he'
  rw [key e heF x hx, key e' he'F x' hx']
  have h5 : c1 e * e s + c1 e' * e' s ≤ ∑ f ∈ F, c1 f * f s := by
    have hp := Finset.sum_pair (f := fun g => c1 g * g s) hne
    rw [← hp]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro f hf
      simp only [Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl <;> assumption
    · intro f hf _
      exact mul_nonneg (hc10 f hf) (hnn f hf s)
  linarith [hc1' s]

end Extra

section Main7

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem main7 (Sys : GPTSystem E) (hncl : ¬ IsClassical Sys.S) :
    ∃ m : ℕ, Module.finrank ℝ (vectorSpan ℝ Sys.S) + 1 + 1 ≤ m ∧
      ∃ A : Fin m → Sys.S → ℝ, A ∈ Meas (effects Sys.S) 1 (Fin m) ∧
        IsIntersubjective (effects Sys.S) 1 A ∧
        ¬ IsCompletelyIntersubjective (effects Sys.S) 1 A := by
  classical
  have hne : Sys.S.Nonempty := by
    by_contra h
    apply hncl
    rw [Set.not_nonempty_iff_eq_empty] at h
    refine ⟨0, Fin.elim0, affineIndependent_of_subsingleton ℝ _, ?_⟩
    rw [h, Set.range_eq_empty, convexHull_empty]
  obtain ⟨n, p, L, hL, hLp, hfr⟩ := exists_coords Sys.S
  have hS := Sys.convex
  set B := Bset Sys.S p with hBdef
  set T := B.extremePoints ℝ with hTdef
  have hTB : ∀ e ∈ T, e ∈ B := fun e he => (mem_extremePoints.1 he).1
  -- Step A: `n + 1` distinct extreme points (otherwise `S` is a simplex)
  have hA : ∃ e : Fin (n + 1) → (Sys.S → ℝ), Function.Injective e ∧ ∀ k, e k ∈ T := by
    by_contra hcon
    apply hncl
    have hfin : T.Finite := by
      by_contra hinf
      apply hcon
      haveI : Infinite T := Set.infinite_coe_iff.2 hinf
      let emb := Infinite.natEmbedding T
      refine ⟨fun k => (emb k.val).1, fun k k' h => ?_, fun k => (emb k.val).2⟩
      exact Fin.ext (emb.injective (Subtype.ext h))
    refine classical_of_pairs Sys hne p L hL (pairs_of_card Sys hne p L hL hLp hfin ?_)
    by_contra hgt
    push_neg at hgt
    apply hcon
    let eqv := hfin.toFinset.equivFin
    refine ⟨fun k => (eqv.symm (Fin.castLE hgt k)).1, fun k k' h => ?_, fun k => ?_⟩
    · have h1 := eqv.symm.injective (Subtype.ext h)
      exact Fin.castLE_injective hgt h1
    · exact (hfin.mem_toFinset).1 (eqv.symm (Fin.castLE hgt k)).2
  obtain ⟨e, heinj, heT⟩ := hA
  -- Step B: normalised indecomposable effects
  have hmax : ∀ k, ∃ x : Sys.S, ∀ y, e k y ≤ e k x :=
    fun k => exists_max_aff Sys hne hL (hTB _ (heT k)).1
  choose x hx using hmax
  set M : Fin (n + 1) → ℝ := fun k => e k (x k) with hMdef
  have hMpos : ∀ k, 0 < M k := by
    intro k
    obtain ⟨i, hi⟩ : ∃ i, 0 < e k (p i) := by
      by_contra h
      push_neg at h
      have : ∑ i, e k (p i) ≤ 0 := Finset.sum_nonpos (fun i _ => h i)
      linarith [(hTB _ (heT k)).2.2]
    exact lt_of_lt_of_le hi (hx k (p i))
  set a : Fin (n + 1) → Sys.S → ℝ := fun k => (M k)⁻¹ • e k with hadef
  have ha_eff : ∀ k, a k ∈ effects Sys.S := by
    intro k
    have hM := hMpos k
    refine ⟨aff_smul (hTB _ (heT k)).1 _, ?_, ?_⟩
    · intro s
      have := (hTB _ (heT k)).2.1 s
      simp only [hadef, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
      positivity
    · intro s
      have := hx k s
      simp only [hadef, Pi.smul_apply, smul_eq_mul, Pi.one_apply]
      rw [inv_mul_le_iff₀ hM, mul_one]
      exact this
  have ha_one : ∀ k, a k (x k) = 1 := by
    intro k
    simp only [hadef, Pi.smul_apply, smul_eq_mul]
    exact inv_mul_cancel₀ (hMpos k).ne'
  have ha_nn : ∀ k s, 0 ≤ a k s := fun k s => (ha_eff k).2.1 s
  have ha_indec : ∀ k, Indec Sys.S (a k) :=
    fun k => (indec_ext hS hL (heT k)).smul (inv_pos.2 (hMpos k))
  have ha_np : ∀ j k, j ≠ k → ∀ t : ℝ, a j ≠ t • a k := by
    intro j k hjk t heq
    apply hjk
    apply heinj
    have hMj := hMpos j
    obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, e j = κ • e k := by
      refine ⟨M j * t * (M k)⁻¹, ?_⟩
      have h1 : e j = M j • a j := by
        simp only [hadef, smul_smul, mul_inv_cancel₀ hMj.ne', one_smul]
      have h2 : a k = (M k)⁻¹ • e k := rfl
      calc e j = M j • a j := h1
        _ = M j • (t • a k) := by rw [heq]
        _ = (M j * t * (M k)⁻¹) • e k := by rw [h2, smul_smul, smul_smul]
    have h2 : κ = 1 := by
      have := (hTB _ (heT j)).2.2
      rw [hκ] at this
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, (hTB _ (heT k)).2.2,
        mul_one] at this
      exact this
    rw [hκ, h2, one_smul]
  -- Step C: a Pareto-maximal family of weights
  set N1 : ℝ := ((n : ℝ) + 1)⁻¹ with hN1
  have hN1pos : 0 < N1 := by positivity
  set Λ : Set (Fin (n + 1) → ℝ) := {l | (∀ k, N1 ≤ l k) ∧ ∀ s, ∑ k, l k * a k s ≤ 1}
    with hΛ
  have hΛne : (fun _ => N1) ∈ Λ := by
    refine ⟨fun k => le_rfl, fun s => ?_⟩
    have h1 : ∀ k, N1 * a k s ≤ N1 := fun k => by
      have := (ha_eff k).2.2 s
      simp only [Pi.one_apply] at this
      nlinarith [ha_nn k s]
    calc ∑ k, N1 * a k s ≤ ∑ _k : Fin (n + 1), N1 := Finset.sum_le_sum (fun k _ => h1 k)
      _ = 1 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hN1]
        push_cast
        field_simp
  have hΛle : ∀ l ∈ Λ, ∀ k, l k ≤ 1 := by
    intro l hl k
    have h1 := hl.2 (x k)
    have h2 : l k * a k (x k) ≤ ∑ j, l j * a j (x k) :=
      Finset.single_le_sum (f := fun j => l j * a j (x k))
        (fun j _ => mul_nonneg (le_trans hN1pos.le (hl.1 j)) (ha_nn j (x k)))
        (Finset.mem_univ k)
    rw [ha_one k, mul_one] at h2
    linarith
  have hΛclosed : IsClosed Λ := by
    have : Λ = (⋂ k, {l : Fin (n + 1) → ℝ | N1 ≤ l k}) ∩ ⋂ s, {l | ∑ k, l k * a k s ≤ 1} := by
      ext l; simp [hΛ]
    rw [this]
    exact (isClosed_iInter fun k => isClosed_le continuous_const (continuous_apply k)).inter
      (isClosed_iInter fun s => isClosed_le (continuous_finsetSum _ fun k _ =>
        (continuous_apply k).mul continuous_const) continuous_const)
  have hΛc : IsCompact Λ := by
    refine (isCompact_univ_pi (fun _ : Fin (n + 1) => isCompact_Icc (a := N1) (b := 1))).of_isClosed_subset
      hΛclosed ?_
    intro l hl k _
    exact ⟨hl.1 k, hΛle l hl k⟩
  obtain ⟨lam, hlamΛ, hlammax⟩ := hΛc.exists_isMaxOn ⟨_, hΛne⟩
    (continuous_finsetSum _ fun k _ => continuous_apply k).continuousOn
  have hpareto : ∀ k (t : ℝ), 0 ≤ t → (∀ s, ∑ j, lam j * a j s + t * a k s ≤ 1) → t = 0 := by
    intro k t ht hfeas
    set l' : Fin (n + 1) → ℝ := lam + Pi.single k t with hl'
    have hsingle : ∀ j, 0 ≤ (Pi.single k t : Fin (n + 1) → ℝ) j := by
      intro j
      by_cases hj : j = k
      · subst hj; simp [ht]
      · simp [hj]
    have hl'Λ : l' ∈ Λ := by
      refine ⟨fun j => ?_, fun s => ?_⟩
      · simp only [hl', Pi.add_apply]
        linarith [hlamΛ.1 j, hsingle j]
      · have := hfeas s
        simp only [hl', Pi.add_apply, add_mul, Finset.sum_add_distrib]
        have h2 : ∑ j, (Pi.single k t : Fin (n + 1) → ℝ) j * a j s = t * a k s := by
          rw [Finset.sum_eq_single k]
          · simp
          · intro j _ hj; simp [hj]
          · intro h; exact absurd (Finset.mem_univ k) h
        rw [h2]
        exact this
    have h3 := isMaxOn_iff.1 hlammax l' hl'Λ
    simp only [hl', Pi.add_apply, Finset.sum_add_distrib] at h3
    have h4 : ∑ j, (Pi.single k t : Fin (n + 1) → ℝ) j = t := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ k) h
    linarith
  have hlam0 : ∀ k, 0 ≤ lam k := fun k => le_trans hN1pos.le (hlamΛ.1 k)
  have hlam1 : ∀ k, lam k ≤ 1 := hΛle lam hlamΛ
  -- Step D: the measurement
  set r : Sys.S → ℝ := 1 - ∑ k, lam k • a k with hrdef
  have hr_apply : ∀ s, r s = 1 - ∑ k, lam k * a k s := by
    intro s
    simp [hrdef, Finset.sum_apply]
  have hr_eff : r ∈ effects Sys.S := by
    refine ⟨aff_sub (isAffineOn_one _)
      (aff_fsumF _ _ (fun k _ => aff_smul (ha_eff k).1 _)), ?_, ?_⟩
    · intro s
      rw [Pi.zero_apply, hr_apply]
      linarith [hlamΛ.2 s]
    · intro s
      rw [Pi.one_apply, hr_apply]
      have := Finset.sum_nonneg (fun k (_ : k ∈ Finset.univ) => mul_nonneg (hlam0 k) (ha_nn k s))
      linarith
  have hla_eff : ∀ k, lam k • a k ∈ effects Sys.S := by
    intro k
    refine ⟨aff_smul (ha_eff k).1 _, ?_, ?_⟩
    · intro s
      have := ha_nn k s
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      exact mul_nonneg (hlam0 k) this
    · intro s
      have h1 := ha_nn k s
      have h2 := (ha_eff k).2.2 s
      simp only [Pi.smul_apply, smul_eq_mul, Pi.one_apply] at h2 ⊢
      nlinarith [hlam0 k, hlam1 k]
  set C : Fin (n + 2) → Sys.S → ℝ := Fin.cons r (fun k => lam k • a k) with hCdef
  have hCsum : ∑ y, C y = 1 := by
    rw [Fin.sum_univ_succ]
    simp only [hCdef, Fin.cons_zero, Fin.cons_succ, hrdef]
    abel
  have hCmeas : C ∈ Meas (effects Sys.S) 1 (Fin (n + 2)) := by
    refine ⟨fun y => ?_, hCsum⟩
    refine Fin.cases ?_ (fun k => ?_) y
    · simpa [hCdef] using hr_eff
    · simpa [hCdef] using hla_eff k
  -- Step E: sharpness
  have hz_r : ∀ k, ∀ c ∈ effects Sys.S, c ≤ r → c ≤ lam k • a k → c ≤ 0 := by
    intro k c hc h1 h2
    obtain ⟨t, ht⟩ := ha_indec k c hc.1 hc.2.1 (lam k) h2
    have ht0 : 0 ≤ t := by
      have := hc.2.1 (x k)
      rw [ht] at this
      simpa [ha_one k] using this
    have hfeas : ∀ s, ∑ j, lam j * a j s + t * a k s ≤ 1 := by
      intro s
      have := h1 s
      rw [ht, hr_apply] at this
      simp only [Pi.smul_apply, smul_eq_mul] at this
      linarith
    have := hpareto k t ht0 hfeas
    rw [ht, this, zero_smul]
  have hz_jk : ∀ j k, j ≠ k → ∀ c ∈ effects Sys.S, c ≤ lam j • a j → c ≤ lam k • a k →
      c ≤ 0 := by
    intro j k hjk c hc h1 h2
    obtain ⟨t, ht⟩ := ha_indec j c hc.1 hc.2.1 (lam j) h1
    obtain ⟨t', ht'⟩ := ha_indec k c hc.1 hc.2.1 (lam k) h2
    by_cases htz : t = 0
    · rw [ht, htz, zero_smul]
    · exfalso
      apply ha_np j k hjk (t' / t)
      have h3 : t • a j = t' • a k := ht.symm.trans ht'
      funext s
      have h4 := congrFun h3 s
      simp only [Pi.smul_apply, smul_eq_mul] at h4 ⊢
      field_simp
      linarith
  have hCsharp : IsSharp (effects Sys.S) 1 C := by
    intro y y' hyy' c hc h1 h2
    have hz : (1 - 1 : ℝ) • (1 : Sys.S → ℝ) = 0 := by simp
    rw [hz]
    induction y using Fin.cases with
    | zero =>
      induction y' using Fin.cases with
      | zero => exact absurd rfl hyy'
      | succ k =>
        simp only [hCdef, Fin.cons_zero, Fin.cons_succ] at h1 h2
        exact hz_r k c hc h1 h2
    | succ j =>
      induction y' using Fin.cases with
      | zero =>
        simp only [hCdef, Fin.cons_zero, Fin.cons_succ] at h1 h2
        exact hz_r j c hc h2 h1
      | succ k =>
        simp only [hCdef, Fin.cons_zero, Fin.cons_succ] at h1 h2
        exact hz_jk j k (fun h => hyy' (by rw [h])) c hc h1 h2
  have hCis : IsIntersubjective (effects Sys.S) 1 C := (proposition_1 Sys C hCmeas).2 hCsharp
  -- Step F: not completely intersubjective
  have hnotcis : ¬ IsCompletelyIntersubjective (effects Sys.S) 1 C := by
    intro hcis
    have hlam_one : ∀ k, lam k = 1 := by
      intro k
      have hB1eff : 1 - lam k • a k ∈ effects Sys.S := by
        refine ⟨aff_sub (isAffineOn_one _) (aff_smul (ha_eff k).1 _), ?_, ?_⟩
        · intro s
          have h1 := ha_nn k s
          have h2 := (ha_eff k).2.2 s
          simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Pi.sub_apply,
            Pi.one_apply] at h2 ⊢
          nlinarith [hlam0 k, hlam1 k]
        · intro s
          have h1 := ha_nn k s
          simp only [Pi.smul_apply, smul_eq_mul, Pi.one_apply, Pi.sub_apply]
          nlinarith [hlam0 k]
      have hBmeas : ![lam k • a k, 1 - lam k • a k] ∈ Meas (effects Sys.S) 1 (Fin 2) := by
        refine ⟨fun y => ?_, ?_⟩
        · fin_cases y
          · exact hla_eff k
          · exact hB1eff
        · rw [Fin.sum_univ_two]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          abel
      have hcg : IsCoarseGraining C ![lam k • a k, 1 - lam k • a k] := by
        have h0 : ∑ y ∈ Finset.univ.filter (fun y : Fin (n + 2) =>
            (if y = k.succ then (0 : Fin 2) else 1) = 0), C y =
            ![lam k • a k, 1 - lam k • a k] 0 := by
          have hf : Finset.univ.filter (fun y : Fin (n + 2) =>
              (if y = k.succ then (0 : Fin 2) else 1) = 0) = {k.succ} := by
            ext y
            by_cases hy : y = k.succ <;> simp [hy]
          rw [hf, Finset.sum_singleton]
          simp [hCdef]
        have h1 : ∑ y ∈ Finset.univ.filter (fun y : Fin (n + 2) =>
            (if y = k.succ then (0 : Fin 2) else 1) = 1), C y =
            ![lam k • a k, 1 - lam k • a k] 1 := by
          have hf : Finset.univ.filter (fun y : Fin (n + 2) =>
              (if y = k.succ then (0 : Fin 2) else 1) = 1) = Finset.univ.erase k.succ := by
            ext y
            by_cases hy : y = k.succ <;> simp [hy]
          rw [hf, Finset.sum_erase_eq_sub (Finset.mem_univ _), hCsum]
          simp [hCdef]
        refine ⟨fun y => if y = k.succ then 0 else 1, fun y => ?_⟩
        fin_cases y
        · exact h0
        · exact h1
      have hB := hcis (Fin 2) _ hBmeas hcg
      have hBs := (proposition_1 Sys _ hBmeas).1 hB
      by_contra hne1
      exact not_sharp_two (ha_eff k) (x k) (ha_one k) (lt_of_lt_of_le hN1pos (hlamΛ.1 k))
        (lt_of_le_of_ne (hlam1 k) hne1) hBs
    have hsum_le : ∀ s, ∑ k, a k s ≤ 1 := by
      intro s
      have := hlamΛ.2 s
      simp only [hlam_one, one_mul] at this
      exact this
    have hdelta : ∀ j k, j ≠ k → a j (x k) = 0 := by
      intro j k hjk
      have h1 := hsum_le (x k)
      have h2 : a j (x k) + a k (x k) ≤ ∑ i, a i (x k) := by
        have hp := Finset.sum_pair (f := fun i => a i (x k)) hjk
        rw [← hp]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun i _ _ => ha_nn i (x k))
      rw [ha_one k] at h2
      linarith [ha_nn j (x k)]
    let v : Fin (n + 1) → (Fin n → ℝ) := fun k i => a k (p i)
    have hv : LinearIndependent ℝ v := by
      rw [linearIndependent_iff']
      intro s g hg j hj
      have hfaff : IsAffineOn Sys.S (∑ k ∈ s, g k • a k) :=
        aff_fsumF s _ (fun k _ => aff_smul (ha_eff k).1 _)
      have hfp : ∀ i, (∑ k ∈ s, g k • a k) (p i) = 0 := by
        intro i
        have := congrFun hg i
        simp only [v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
        exact this
      have hf0 : ∀ y, (∑ k ∈ s, g k • a k) y = 0 := by
        intro y
        rw [rep hS hL hfaff y]
        simp [hfp]
      have h5 := hf0 (x j)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h5
      rw [Finset.sum_eq_single j (fun k _ hkj => by rw [hdelta k j hkj, mul_zero])
        (fun h => absurd hj h), ha_one j, mul_one] at h5
      exact h5
    have h6 := hv.fintype_card_le_finrank
    simp only [Fintype.card_fin, Module.finrank_fin_fun] at h6
    omega
  exact ⟨n + 2, by omega, C, hCmeas, hCis, hnotcis⟩

end Main7

end L7

open L7 in
theorem solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (Sys : GPTSystem E)
    (hncl : ¬ IsClassical Sys.S) :
    ∃ m : ℕ, Module.finrank ℝ (vectorSpan ℝ Sys.S) + 1 + 1 ≤ m ∧
      ∃ A : Fin m → Sys.S → ℝ, A ∈ Meas (effects Sys.S) 1 (Fin m) ∧ IsIntersubjective (effects Sys.S) 1 A ∧
        ¬ IsCompletelyIntersubjective (effects Sys.S) 1 A :=
  main7 Sys hncl
