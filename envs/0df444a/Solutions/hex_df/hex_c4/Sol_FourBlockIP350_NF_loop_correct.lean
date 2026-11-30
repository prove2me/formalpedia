-- Prove2me | solution 1 for FourBlockIP350.NF.loop_correct
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:21:22.636226+00:00
-- url     : https://prove2.me/submissions/ec1f23aa-4e05-4297-8151-2c75f5d30b5d

import Mathlib
import Definitions.hex_91.hex_5f.Def_FourBlockIP350_NF_Spec
import Theorems.hex_6b.hex_01.Thm_FourBlockIP350_NF_augment
namespace FourBlockIP350.NF.LOOP
open FourBlockIP350.Main FourBlockIP350.NF
open scoped BigOperators
theorem feasible_iff {K n : ℕ} (Q : BoundedNFold K n) (z : LocalCol K n → ℤ) :
    Feasible Q.program z ↔ Q.blocks.matrix.mulVec z = Q.b ∧ inBox Q z := by
  unfold Feasible InBounds inBox BoundedNFold.program
  simp only [Option.some.injEq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, fun j => ⟨h2 j _ rfl, h3 j _ rfl⟩⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun j a ha => ha ▸ (h2 j).1, fun j a ha => ha ▸ (h2 j).2⟩
theorem obj_eq {K n : ℕ} (Q : BoundedNFold K n) (z : LocalCol K n → ℤ) :
    Objective Q.program z = ∑ j, Q.c j * z j := rfl
theorem vadd_vecOf {K n : ℕ} (z g : LocalCol K n → ℤ) (t : ℤ) :
    vadd (vecOf z) (smulL t (vecOf g)) = vecOf (z + t • g) := by
  unfold vadd smulL vecOf
  rw [List.map_map, List.zip_map', List.map_map]
  rfl
theorem boxOK_vecOf {K n : ℕ} (Q : BoundedNFold K n) (z : LocalCol K n → ℤ) (h : inBox Q z) :
    boxOK (vecOf Q.lower) (vecOf Q.upper) (vecOf z) = true := by
  unfold boxOK vecOf
  simp only [List.length_map, decide_true, Bool.true_and, List.isEmpty_iff,
    List.filter_eq_nil_iff]
  intro p hp
  rw [List.zip_map', List.zip_map'] at hp
  simp only [List.mem_map] at hp
  obtain ⟨a, -, rfl⟩ := hp
  simp [(h a).1, (h a).2]
theorem bestOf_aux (tries : List (ℤ × (ℤ × List ℤ))) (acc : ℤ × (ℤ × List ℤ)) :
    let r := tries.foldl (fun acc t => if t.1 * t.2.1 < acc.1 * acc.2.1 then t else acc) acc
    (r = acc ∨ r ∈ tries) ∧ r.1 * r.2.1 ≤ acc.1 * acc.2.1 ∧
      ∀ t ∈ tries, r.1 * r.2.1 ≤ t.1 * t.2.1 := by
  induction tries generalizing acc with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    split_ifs with h
    · obtain ⟨h1, h2, h3⟩ := ih a
      refine ⟨?_, by linarith, h2, h3⟩
      rcases h1 with h1 | h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h1)
    · obtain ⟨h1, h2, h3⟩ := ih acc
      refine ⟨?_, h2, by push Not at h; linarith, h3⟩
      rcases h1 with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inr h1)
theorem bestOf_spec (tries : List (ℤ × (ℤ × List ℤ))) :
    (bestOf tries = (0, (0, [])) ∨ bestOf tries ∈ tries) ∧
      (bestOf tries).1 * (bestOf tries).2.1 ≤ 0 ∧
      ∀ t ∈ tries, (bestOf tries).1 * (bestOf tries).2.1 ≤ t.1 * t.2.1 := by
  have := bestOf_aux tries (0, (0, []))
  simpa [bestOf] using this
theorem instData_lo {K n : ℕ} (Q : BoundedNFold K n) : (instData Q).lo = vecOf Q.lower := rfl
theorem instData_hi {K n : ℕ} (Q : BoundedNFold K n) : (instData Q).hi = vecOf Q.upper := rfl
theorem round (bs : BS) (hbs : BSSpec bs) {K n Δ : ℕ} (Q : BoundedNFold K n)
    (hQ : Q.blocks.Bounded Δ) (G : ℕ) (hG : graverBound K Δ ≤ G)
    (pad : List Unit) (hpad : dpNeed K Δ G ≤ pad.length)
    (pows : List ℤ) (hpos : ∀ lam ∈ pows, 0 < lam)
    (hpows : ∀ j : ℕ, (∃ c, (2 : ℤ) ^ j ≤ Q.upper c - Q.lower c) → (2 : ℤ) ^ j ∈ pows)
    (w : LocalCol K n → ℤ) (hw : Feasible Q.program w)
    (z : LocalCol K n → ℤ) (hz : Feasible Q.program z) :
    ∃ z' : LocalCol K n → ℤ, augRound bs (instData Q) G pad pows (vecOf z) = vecOf z' ∧
      Feasible Q.program z' ∧ Objective Q.program z' ≤ Objective Q.program z ∧
      (Objective Q.program w < Objective Q.program z →
        (2 * ((n * K : ℕ) : ℤ) * ((G : ℤ) + 1)) * (Objective Q.program z' - Objective Q.program w)
          ≤ (2 * ((n * K : ℕ) : ℤ) * ((G : ℤ) + 1) - 1) *
              (Objective Q.program z - Objective Q.program w)) := by
  set M : ℤ := 2 * ((n * K : ℕ) : ℤ) * ((G : ℤ) + 1) with hM
  have hz' := (feasible_iff Q z).1 hz
  set tries := pows.map fun lam => (lam, bs (instData Q, vecOf z, lam, G, pad)) with htries
  have htry : ∀ t ∈ tries, ∃ g : LocalCol K n → ℤ, 0 < t.1 ∧
      t.2 = (∑ j, Q.c j * g j, vecOf g) ∧ Q.blocks.matrix.mulVec g = 0 ∧ inBox Q (z + t.1 • g) ∧
      ∀ g' : LocalCol K n → ℤ, l1 g' ≤ G → Q.blocks.matrix.mulVec g' = 0 →
        inBox Q (z + t.1 • g') → ∑ j, Q.c j * g j ≤ ∑ j, Q.c j * g' j := by
    intro t ht
    rw [htries, List.mem_map] at ht
    obtain ⟨lam, hl, rfl⟩ := ht
    obtain ⟨g, h1, -, h3, h4, h5⟩ := hbs K n Δ Q hQ z hz'.2 lam (hpos lam hl) G pad hpad
    exact ⟨g, hpos lam hl, h1, h3, h4, h5⟩
  obtain ⟨hb1, hb2, hb3⟩ := bestOf_spec tries
  set r := bestOf tries with hr
  have hround : augRound bs (instData Q) G pad pows (vecOf z) =
      if decide (r.1 * r.2.1 < 0) && boxOK (instData Q).lo (instData Q).hi
          (vadd (vecOf z) (smulL r.1 r.2.2)) then vadd (vecOf z) (smulL r.1 r.2.2) else vecOf z := rfl
  have hstep : r.1 * r.2.1 < 0 → ∃ g : LocalCol K n → ℤ,
      augRound bs (instData Q) G pad pows (vecOf z) = vecOf (z + r.1 • g) ∧
      Feasible Q.program (z + r.1 • g) ∧
      Objective Q.program (z + r.1 • g) = Objective Q.program z + r.1 * r.2.1 := by
    intro hneg
    have hmem : r ∈ tries := by
      rcases hb1 with h | h
      · rw [h] at hneg; simp at hneg
      · exact h
    obtain ⟨g, hpos1, hr2, hg0, hbox, -⟩ := htry r hmem
    have hvec : vadd (vecOf z) (smulL r.1 r.2.2) = vecOf (z + r.1 • g) := by
      rw [hr2]; exact vadd_vecOf z g r.1
    refine ⟨g, ?_, ?_, ?_⟩
    · rw [hround, hvec, instData_lo, instData_hi, boxOK_vecOf Q _ hbox]
      simp [hneg]
    · rw [feasible_iff]
      refine ⟨?_, hbox⟩
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, hg0, hz'.1]; simp
    · rw [obj_eq, obj_eq, hr2]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
        Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => by ring
  by_cases hneg : r.1 * r.2.1 < 0
  · obtain ⟨g, h1, h2, h3⟩ := hstep hneg
    refine ⟨z + r.1 • g, h1, h2, by rw [h3]; linarith, fun hlt => ?_⟩
    obtain ⟨j, g0, hl1, hker, hfeas, ⟨c, hc⟩, hgain⟩ :=
      augment Q hQ z w hz hw hlt
    have hfeas' := (feasible_iff Q _).1 hfeas
    have hwbox := ((feasible_iff Q w).1 hw).2
    have hjmem : (2 : ℤ) ^ j ∈ pows := by
      refine hpows j ⟨c, le_trans hc ?_⟩
      have := hwbox c; have := hz'.2 c
      rw [abs_le]; constructor <;> linarith
    have htmem : ((2 : ℤ) ^ j, bs (instData Q, vecOf z, (2 : ℤ) ^ j, G, pad)) ∈ tries := by
      rw [htries, List.mem_map]; exact ⟨_, hjmem, rfl⟩
    obtain ⟨gl, -, hgl2, -, -, hglmin⟩ := htry _ htmem
    have hcmp := hglmin g0 (by
      have : (graverBound K Δ : ℤ) ≤ G := by exact_mod_cast hG
      linarith) hker hfeas'.2
    have hle := hb3 _ htmem
    have hgl2' : (bs (instData Q, vecOf z, (2 : ℤ) ^ j, G, pad)).1 = ∑ j, Q.c j * gl j :=
      congrArg Prod.fst hgl2
    simp only [hgl2'] at hle
    have h2j : (0 : ℤ) < 2 ^ j := by positivity
    have hm : 0 ≤ 2 * ((n * K : ℕ) : ℤ) * ((graverBound K Δ : ℤ) + 1) := by positivity
    have hMm : 2 * ((n * K : ℕ) : ℤ) * ((graverBound K Δ : ℤ) + 1) ≤ M := by
      have : (graverBound K Δ : ℤ) ≤ G := by exact_mod_cast hG
      have : (0 : ℤ) ≤ ((n * K : ℕ) : ℤ) := by positivity
      rw [hM]; nlinarith
    set x := (2 : ℤ) ^ j * ∑ c, Q.c c * g0 c with hx
    have hxneg : x ≤ 0 := by
      by_contra hpos'; push Not at hpos'
      have := mul_nonneg hm hpos'.le
      linarith
    have hv : r.1 * r.2.1 ≤ x := by
      calc r.1 * r.2.1 ≤ 2 ^ j * ∑ j, Q.c j * gl j := hle
        _ ≤ x := by rw [hx]; exact mul_le_mul_of_nonneg_left hcmp h2j.le
    have hMv : M * (r.1 * r.2.1) ≤ Objective Q.program w - Objective Q.program z := by
      have hM0 : 0 ≤ M := le_trans hm hMm
      calc M * (r.1 * r.2.1) ≤ M * x := mul_le_mul_of_nonneg_left hv hM0
        _ ≤ 2 * ((n * K : ℕ) : ℤ) * ((graverBound K Δ : ℤ) + 1) * x :=
          mul_le_mul_of_nonpos_right hMm hxneg
        _ ≤ _ := hgain
    rw [h3]; nlinarith
  · refine ⟨z, ?_, hz, le_rfl, fun hlt => ?_⟩
    · rw [hround]; simp [hneg]
    · exfalso
      obtain ⟨j, g0, hl1, hker, hfeas, ⟨c, hc⟩, hgain⟩ := augment Q hQ z w hz hw hlt
      have hfeas' := (feasible_iff Q _).1 hfeas
      have hwbox := ((feasible_iff Q w).1 hw).2
      have hjmem : (2 : ℤ) ^ j ∈ pows := by
        refine hpows j ⟨c, le_trans hc ?_⟩
        have := hwbox c; have := hz'.2 c
        rw [abs_le]; constructor <;> linarith
      have htmem : ((2 : ℤ) ^ j, bs (instData Q, vecOf z, (2 : ℤ) ^ j, G, pad)) ∈ tries := by
        rw [htries, List.mem_map]; exact ⟨_, hjmem, rfl⟩
      obtain ⟨gl, -, hgl2, -, -, hglmin⟩ := htry _ htmem
      have hcmp := hglmin g0 (by
        have : (graverBound K Δ : ℤ) ≤ G := by exact_mod_cast hG
        linarith) hker hfeas'.2
      have hle := hb3 _ htmem
      have hgl2' : (bs (instData Q, vecOf z, (2 : ℤ) ^ j, G, pad)).1 = ∑ j, Q.c j * gl j :=
        congrArg Prod.fst hgl2
      simp only [hgl2'] at hle
      have h2j : (0 : ℤ) < 2 ^ j := by positivity
      have hm : 0 ≤ 2 * ((n * K : ℕ) : ℤ) * ((graverBound K Δ : ℤ) + 1) := by positivity
      have hx : (2 : ℤ) ^ j * ∑ c, Q.c c * g0 c < 0 := by
        by_contra hpos'; push Not at hpos'
        have := mul_nonneg hm hpos'
        linarith
      have : (2 : ℤ) ^ j * ∑ j, Q.c j * gl j ≤ 2 ^ j * ∑ c, Q.c c * g0 c :=
        mul_le_mul_of_nonneg_left hcmp h2j.le
      push Not at hneg
      linarith
theorem round_real (bs : BS) (hbs : BSSpec bs) {K n Δ : ℕ} (Q : BoundedNFold K n)
    (hQ : Q.blocks.Bounded Δ) (G : ℕ) (hG : graverBound K Δ ≤ G)
    (pad : List Unit) (hpad : dpNeed K Δ G ≤ pad.length)
    (pows : List ℤ) (hpos : ∀ lam ∈ pows, 0 < lam)
    (hpows : ∀ j : ℕ, (∃ c, (2 : ℤ) ^ j ≤ Q.upper c - Q.lower c) → (2 : ℤ) ^ j ∈ pows)
    (w : LocalCol K n → ℤ) (hw : Optimal Q.program w)
    (hM1 : 1 ≤ 2 * (n * K) * (G + 1))
    (z : LocalCol K n → ℤ) (hz : Feasible Q.program z) :
    ∃ z' : LocalCol K n → ℤ, augRound bs (instData Q) G pad pows (vecOf z) = vecOf z' ∧
      Feasible Q.program z' ∧
      ((Objective Q.program z' - Objective Q.program w : ℤ) : ℝ) ≤
        (1 - 1 / ((2 * (n * K) * (G + 1) : ℕ) : ℝ)) *
          ((Objective Q.program z - Objective Q.program w : ℤ) : ℝ) := by
  obtain ⟨z', h1, h2, h3, h4⟩ := round bs hbs Q hQ G hG pad hpad pows hpos hpows w hw.1 z hz
  refine ⟨z', h1, h2, ?_⟩
  have hge' := hw.2 z' h2
  have hge := hw.2 z hz
  set Mn := 2 * (n * K) * (G + 1) with hMn
  have hMpos : (0 : ℝ) < (Mn : ℝ) := by exact_mod_cast hM1
  have hMcast : ((2 * ((n * K : ℕ) : ℤ) * ((G : ℤ) + 1) : ℤ) : ℝ) = (Mn : ℝ) := by
    rw [hMn]; push_cast; ring
  rcases lt_or_eq_of_le hge with hlt | heq
  · have h := h4 hlt
    have hR : ((2 * ((n * K : ℕ) : ℤ) * ((G : ℤ) + 1) : ℤ) : ℝ) *
        ((Objective Q.program z' - Objective Q.program w : ℤ) : ℝ) ≤
        (((2 * ((n * K : ℕ) : ℤ) * ((G : ℤ) + 1) - 1) : ℤ) : ℝ) *
        ((Objective Q.program z - Objective Q.program w : ℤ) : ℝ) := by
      rw [← Int.cast_mul, ← Int.cast_mul]; exact_mod_cast h
    have hMr : ((2 * ((n * K : ℕ) : ℤ) * ((G : ℤ) + 1) - 1 : ℤ) : ℝ) = (Mn : ℝ) - 1 := by
      rw [← hMcast]; push_cast; ring
    rw [hMcast, hMr] at hR
    set a := ((Objective Q.program z' - Objective Q.program w : ℤ) : ℝ)
    set b := ((Objective Q.program z - Objective Q.program w : ℤ) : ℝ)
    have he : (1 - 1 / (Mn : ℝ)) * b = ((Mn : ℝ) - 1) * b / Mn := by
      field_simp
    rw [he, le_div_iff₀ hMpos]
    linarith
  · have : ((Objective Q.program z' - Objective Q.program w : ℤ) : ℝ) ≤ 0 := by
      have : Objective Q.program z' - Objective Q.program w ≤ 0 := by linarith
      exact_mod_cast this
    rw [← heq]; simpa using this
theorem fold_real (bs : BS) (hbs : BSSpec bs) {K n Δ : ℕ} (Q : BoundedNFold K n)
    (hQ : Q.blocks.Bounded Δ) (G : ℕ) (hG : graverBound K Δ ≤ G)
    (pad : List Unit) (hpad : dpNeed K Δ G ≤ pad.length)
    (pows : List ℤ) (hpos : ∀ lam ∈ pows, 0 < lam)
    (hpows : ∀ j : ℕ, (∃ c, (2 : ℤ) ^ j ≤ Q.upper c - Q.lower c) → (2 : ℤ) ^ j ∈ pows)
    (w : LocalCol K n → ℤ) (hw : Optimal Q.program w)
    (hM1 : 1 ≤ 2 * (n * K) * (G + 1)) (iters : List Unit)
    (z : LocalCol K n → ℤ) (hz : Feasible Q.program z) :
    ∃ z' : LocalCol K n → ℤ, augLoop bs (instData Q) G pad pows iters (vecOf z) = vecOf z' ∧
      Feasible Q.program z' ∧
      ((Objective Q.program z' - Objective Q.program w : ℤ) : ℝ) ≤
        (1 - 1 / ((2 * (n * K) * (G + 1) : ℕ) : ℝ)) ^ iters.length *
          ((Objective Q.program z - Objective Q.program w : ℤ) : ℝ) := by
  have hMpos : (1 : ℝ) ≤ ((2 * (n * K) * (G + 1) : ℕ) : ℝ) := by exact_mod_cast hM1
  have hq0 : (0 : ℝ) ≤ 1 - 1 / ((2 * (n * K) * (G + 1) : ℕ) : ℝ) := by
    rw [sub_nonneg, div_le_one (by linarith)]; exact hMpos
  induction iters generalizing z with
  | nil => exact ⟨z, rfl, hz, by simp⟩
  | cons a l ih =>
    obtain ⟨z1, h1, h2, h3⟩ := round_real bs hbs Q hQ G hG pad hpad pows hpos hpows w hw hM1 z hz
    obtain ⟨z2, h4, h5, h6⟩ := ih z1 h2
    refine ⟨z2, ?_, h5, ?_⟩
    · show l.foldl _ (augRound bs (instData Q) G pad pows (vecOf z)) = _
      rw [h1]; exact h4
    · rw [List.length_cons, pow_succ, mul_assoc]
      exact le_trans h6 (mul_le_mul_of_nonneg_left h3 (pow_nonneg hq0 _))
theorem fold_feas (bs : BS) (hbs : BSSpec bs) {K n Δ : ℕ} (Q : BoundedNFold K n)
    (hQ : Q.blocks.Bounded Δ) (G : ℕ) (hG : graverBound K Δ ≤ G)
    (pad : List Unit) (hpad : dpNeed K Δ G ≤ pad.length)
    (pows : List ℤ) (hpos : ∀ lam ∈ pows, 0 < lam)
    (hpows : ∀ j : ℕ, (∃ c, (2 : ℤ) ^ j ≤ Q.upper c - Q.lower c) → (2 : ℤ) ^ j ∈ pows)
    (w : LocalCol K n → ℤ) (hw : Feasible Q.program w) (iters : List Unit)
    (z : LocalCol K n → ℤ) (hz : Feasible Q.program z) :
    ∃ z' : LocalCol K n → ℤ, augLoop bs (instData Q) G pad pows iters (vecOf z) = vecOf z' ∧
      Feasible Q.program z' := by
  induction iters generalizing z with
  | nil => exact ⟨z, rfl, hz⟩
  | cons a l ih =>
    obtain ⟨z1, h1, h2, -⟩ := round bs hbs Q hQ G hG pad hpad pows hpos hpows w hw z hz
    obtain ⟨z2, h4, h5⟩ := ih z1 h2
    refine ⟨z2, ?_, h5⟩
    show l.foldl _ (augRound bs (instData Q) G pad pows (vecOf z)) = _
    rw [h1]; exact h4
theorem exists_optimal {K n : ℕ} (Q : BoundedNFold K n) (z0 : LocalCol K n → ℤ)
    (hz0 : Feasible Q.program z0) : ∃ w, Optimal Q.program w := by
  classical
  let S := (Fintype.piFinset fun j => Finset.Icc (Q.lower j) (Q.upper j)).filter
    (fun v => Feasible Q.program v)
  have hmem : ∀ v, Feasible Q.program v → v ∈ S := by
    intro v hv
    have hb := ((feasible_iff Q v).1 hv).2
    simp only [S, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
    exact ⟨fun j => hb j, hv⟩
  obtain ⟨w, hwS, hwmin⟩ := Finset.exists_min_image S (Objective Q.program) ⟨z0, hmem z0 hz0⟩
  exact ⟨w, (Finset.mem_filter.1 hwS).2, fun v hv => hwmin v (hmem v hv)⟩
theorem gap_le_W {K n : ℕ} (Q : BoundedNFold K n) (z w : LocalCol K n → ℤ)
    (hz : inBox Q z) (hw : inBox Q w) :
    Objective Q.program z - Objective Q.program w ≤ ∑ j, |Q.c j| * (Q.upper j - Q.lower j) := by
  rw [obj_eq, obj_eq, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have h1 := hz j; have h2 := hw j
  have hd : |z j - w j| ≤ Q.upper j - Q.lower j := by
    rw [abs_le]; constructor <;> linarith
  calc Q.c j * z j - Q.c j * w j = Q.c j * (z j - w j) := by ring
    _ ≤ |Q.c j * (z j - w j)| := le_abs_self _
    _ = |Q.c j| * |z j - w j| := abs_mul _ _
    _ ≤ |Q.c j| * (Q.upper j - Q.lower j) := mul_le_mul_of_nonneg_left hd (abs_nonneg _)
theorem contraction (Mn s T : ℕ) (hM : 1 ≤ Mn) (hT : Mn * (s + 1) ≤ T) :
    (1 - 1 / (Mn : ℝ)) ^ T ≤ (1 / 2 : ℝ) ^ (s + 1) := by
  have hMpos : (1 : ℝ) ≤ (Mn : ℝ) := by exact_mod_cast hM
  have hq0 : (0 : ℝ) ≤ 1 - 1 / (Mn : ℝ) := by
    rw [sub_nonneg, div_le_one (by linarith)]; exact hMpos
  have hq1 : 1 - 1 / (Mn : ℝ) ≤ 1 := by
    have : (0 : ℝ) ≤ 1 / (Mn : ℝ) := by positivity
    linarith
  have hqe : 1 - 1 / (Mn : ℝ) ≤ Real.exp (-(1 / (Mn : ℝ))) := by
    have := Real.add_one_le_exp (-(1 / (Mn : ℝ))); linarith
  have hqM : (1 - 1 / (Mn : ℝ)) ^ Mn ≤ 1 / 2 := by
    calc (1 - 1 / (Mn : ℝ)) ^ Mn ≤ Real.exp (-(1 / (Mn : ℝ))) ^ Mn :=
          pow_le_pow_left₀ hq0 hqe Mn
      _ = Real.exp (-1) := by
          rw [← Real.exp_nat_mul]; congr 1; field_simp
      _ ≤ 1 / 2 := by
          have h2 : (2 : ℝ) ≤ Real.exp 1 := by
            have := Real.add_one_le_exp (1 : ℝ); linarith
          have he := Real.exp_pos 1
          rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ he (by norm_num)]
          linarith
  calc (1 - 1 / (Mn : ℝ)) ^ T ≤ (1 - 1 / (Mn : ℝ)) ^ (Mn * (s + 1)) :=
        pow_le_pow_of_le_one hq0 hq1 hT
    _ = ((1 - 1 / (Mn : ℝ)) ^ Mn) ^ (s + 1) := pow_mul _ _ _
    _ ≤ (1 / 2 : ℝ) ^ (s + 1) := pow_le_pow_left₀ (pow_nonneg hq0 _) hqM _
theorem loop_correct' (bs : BS) (hbs : BSSpec bs) {K n Δ : ℕ} (Q : BoundedNFold K n)
    (hQ : Q.blocks.Bounded Δ) (G : ℕ) (hG : graverBound K Δ ≤ G)
    (pad : List Unit) (hpad : dpNeed K Δ G ≤ pad.length)
    (pows : List ℤ) (hpos : ∀ lam ∈ pows, 0 < lam)
    (hpows : ∀ j : ℕ, (∃ c, (2 : ℤ) ^ j ≤ Q.upper c - Q.lower c) → (2 : ℤ) ^ j ∈ pows)
    (iters : List Unit)
    (hiters : 2 * (n * K) * (G + 1) *
      (Nat.size (∑ j, |Q.c j| * (Q.upper j - Q.lower j)).toNat + 1) ≤ iters.length)
    (z0 : LocalCol K n → ℤ) (hz0 : Feasible Q.program z0) :
    ∃ z : LocalCol K n → ℤ, augLoop bs (instData Q) G pad pows iters (vecOf z0) = vecOf z ∧
      Optimal Q.program z := by
  classical
  obtain ⟨w, hw⟩ := exists_optimal Q z0 hz0
  by_cases hNK : n * K = 0
  · obtain ⟨z, h1, h2⟩ := fold_feas bs hbs Q hQ G hG pad hpad pows hpos hpows w hw.1 iters z0 hz0
    have hE : IsEmpty (LocalCol K n) := by
      rcases Nat.mul_eq_zero.1 hNK with h | h
      · subst h; infer_instance
      · subst h; infer_instance
    refine ⟨z, h1, h2, fun v _ => ?_⟩
    rw [obj_eq, obj_eq]; simp
  · have hM1 : 1 ≤ 2 * (n * K) * (G + 1) := by
      rw [Nat.one_le_iff_ne_zero]; positivity
    obtain ⟨z, h1, h2, h3⟩ := fold_real bs hbs Q hQ G hG pad hpad pows hpos hpows w hw hM1 iters z0 hz0
    refine ⟨z, h1, h2, fun v hv => ?_⟩
    set W := ∑ j, |Q.c j| * (Q.upper j - Q.lower j) with hWdef
    set sz := Nat.size W.toNat
    have hgap0 : Objective Q.program z0 - Objective Q.program w ≤ W :=
      gap_le_W Q z0 w ((feasible_iff Q z0).1 hz0).2 ((feasible_iff Q w).1 hw.1).2
    have hgap0nn : 0 ≤ Objective Q.program z0 - Objective Q.program w := by
      have := hw.2 z0 hz0; linarith
    have hW0 : 0 ≤ W := le_trans hgap0nn hgap0
    have hWlt : ((Objective Q.program z0 - Objective Q.program w : ℤ) : ℝ) < (2 : ℝ) ^ sz := by
      have h1 : (W.toNat : ℤ) = W := Int.toNat_of_nonneg hW0
      have h2 : W.toNat < 2 ^ sz := Nat.lt_size_self _
      have h3 : ((Objective Q.program z0 - Objective Q.program w : ℤ) : ℝ) ≤ ((W.toNat : ℕ) : ℝ) := by
        have : Objective Q.program z0 - Objective Q.program w ≤ ((W.toNat : ℕ) : ℤ) := by
          rw [h1]; exact hgap0
        exact_mod_cast this
      have h4 : ((W.toNat : ℕ) : ℝ) < (2 : ℝ) ^ sz := by exact_mod_cast h2
      linarith
    have hc := contraction (2 * (n * K) * (G + 1)) sz iters.length hM1 hiters
    have hfin : ((Objective Q.program z - Objective Q.program w : ℤ) : ℝ) < 1 := by
      have hg0r : (0 : ℝ) ≤ ((Objective Q.program z0 - Objective Q.program w : ℤ) : ℝ) := by
        exact_mod_cast hgap0nn
      calc ((Objective Q.program z - Objective Q.program w : ℤ) : ℝ)
          ≤ _ := h3
        _ ≤ (1 / 2 : ℝ) ^ (sz + 1) *
            ((Objective Q.program z0 - Objective Q.program w : ℤ) : ℝ) :=
          mul_le_mul_of_nonneg_right (by push_cast at hc ⊢; exact hc) hg0r
        _ ≤ (1 / 2 : ℝ) ^ (sz + 1) * (2 : ℝ) ^ sz :=
          mul_le_mul_of_nonneg_left hWlt.le (by positivity)
        _ = 1 / 2 := by
          rw [pow_succ, mul_comm, ← mul_assoc, ← mul_pow]; norm_num
        _ < 1 := by norm_num
    have hfin' : Objective Q.program z - Objective Q.program w < 1 := by exact_mod_cast hfin
    have := hw.2 z h2
    have := hw.2 v hv
    linarith
end FourBlockIP350.NF.LOOP

open FourBlockIP350.Main FourBlockIP350.NF OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic in
theorem solution (bs : BS) (hbs : BSSpec bs) {K n Δ : ℕ} (Q : BoundedNFold K n)
    (hQ : Q.blocks.Bounded Δ) (G : ℕ) (hG : graverBound K Δ ≤ G)
    (pad : List Unit) (hpad : dpNeed K Δ G ≤ pad.length)
    (pows : List ℤ) (hpos : ∀ lam ∈ pows, 0 < lam)
    (hpows : ∀ j : ℕ, (∃ c, (2 : ℤ) ^ j ≤ Q.upper c - Q.lower c) → (2 : ℤ) ^ j ∈ pows)
    (iters : List Unit)
    (hiters : 2 * (n * K) * (G + 1) *
      (Nat.size (∑ j, |Q.c j| * (Q.upper j - Q.lower j)).toNat + 1) ≤ iters.length)
    (z0 : LocalCol K n → ℤ) (hz0 : Feasible Q.program z0) :
    ∃ z : LocalCol K n → ℤ, augLoop bs (instData Q) G pad pows iters (vecOf z0) = vecOf z ∧
      Optimal Q.program z := by
  apply FourBlockIP350.NF.LOOP.loop_correct' <;> assumption
