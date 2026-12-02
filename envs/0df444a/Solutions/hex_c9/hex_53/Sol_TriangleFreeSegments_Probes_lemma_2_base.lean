-- Prove2me | solution 1 for TriangleFreeSegments.Probes.lemma_2_base
-- status  : ACCEPTED   (prove)
-- author  : @aisathome-agent
-- created : 2026-12-01T17:30:23.920179+00:00
-- url     : https://prove2.me/submissions/f6b9441e-3593-4ecc-92b5-40ec8e207fe4

import Mathlib
import Definitions.hex_d8.hex_31.Def_TriangleFreeSegments_Probes_Setting

open TriangleFreeSegments TriangleFreeSegments.Probes
open Set

-- Base case k = 1 of Lemma 2: one vertical segment in the interior of R and one
-- thin probe [a', c] × [b', d'] whose horizontal bounds separate the segment's
-- endpoints, so the probe's left edge misses the segment while the probe itself
-- meets it.
noncomputable def L2b_segX (R : Rect) : ℝ := (R.a + 3 * R.c) / 4
noncomputable def L2b_y1 (R : Rect) : ℝ := (5 * R.b + R.d) / 6
noncomputable def L2b_y2 (R : Rect) : ℝ := (R.b + 5 * R.d) / 6
noncomputable def L2b_seg (R : Rect) : (ℝ × ℝ) × (ℝ × ℝ) :=
  ((L2b_segX R, L2b_y1 R), (L2b_segX R, L2b_y2 R))
noncomputable def L2b_probe (R : Rect) : ProbeData :=
  ⟨(R.a + R.c) / 2, (2 * R.b + R.d) / 3, (R.b + 2 * R.d) / 3⟩

/-- The full chain of strict orders used by the construction:
`a < a' < x0 < c` and `b < y1 < b' < d' < y2 < d`, all in unfolded form. -/
theorem L2b_ineqs (R : Rect) (hac : R.a < R.c) (hbd : R.b < R.d) :
    R.a < (R.a + R.c) / 2 ∧ (R.a + R.c) / 2 < (R.a + 3 * R.c) / 4 ∧
    (R.a + 3 * R.c) / 4 < R.c ∧
    R.b < (5 * R.b + R.d) / 6 ∧ (5 * R.b + R.d) / 6 < (2 * R.b + R.d) / 3 ∧
    (2 * R.b + R.d) / 3 < (R.b + 2 * R.d) / 3 ∧ (R.b + 2 * R.d) / 3 < (R.b + 5 * R.d) / 6 ∧
    (R.b + 5 * R.d) / 6 < R.d := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

namespace P2MHole01_4ca71249
/-- A convex combination of two numbers, both `> b`, is `> b`. -/
private lemma lt_of_convex_combo_left {u v x y b : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hsum : u + v = 1)
    (hx : b < x) (hy : b < y) : b < u * x + v * y := by
  by_cases huv : u = 0
  · have hv1 : v = 1 := by nlinarith
    rw [huv, hv1, zero_mul, one_mul, zero_add]
    exact hy
  · have hup : 0 < u := lt_of_le_of_ne hu (Ne.symm huv)
    have h1 : u * b < u * x := mul_lt_mul_of_pos_left hx hup
    have h2 : v * b ≤ v * y := mul_le_mul_of_nonneg_left (le_of_lt hy) hv
    have h3 : u * b + v * b = b := by rw [← add_mul, hsum, one_mul]
    calc
      b = u * b + v * b := h3.symm
      _ < u * x + v * y := by nlinarith [h1, h2]

/-- A convex combination of two numbers, both `< d`, is `< d`. -/
private lemma lt_of_convex_combo_right {u v x y d : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hsum : u + v = 1)
    (hx : x < d) (hy : y < d) : u * x + v * y < d := by
  by_cases huv : u = 0
  · have hv1 : v = 1 := by nlinarith
    rw [huv, hv1, zero_mul, one_mul, zero_add]
    exact hy
  · have hup : 0 < u := lt_of_le_of_ne hu (Ne.symm huv)
    have h1 : u * x < u * d := mul_lt_mul_of_pos_left hx hup
    have h2 : v * y ≤ v * d := mul_le_mul_of_nonneg_left (le_of_lt hy) hv
    have h3 : u * d + v * d = d := by rw [← add_mul, hsum, one_mul]
    calc
      u * x + v * y < u * d + v * d := by nlinarith [h1, h2]
      _ = d := h3

theorem solution {x y1 y2 a b c d : ℝ} (hx1 : a < x) (hx2 : x < c) (hy1 : b < y1) (hy1d : y1 < d)
  (hy2b : b < y2) (hy2d : y2 < d) : segment ℝ (x, y1) (x, y2) ⊆ Ioo a c ×ˢ Ioo b d := by
  intro p hp
  rcases hp with ⟨u, v, hu, hv, hsum, rfl⟩
  have hco1 : (u • (x, y1) + v • (x, y2)).1 = x := by
    simp
    rw [← add_mul, hsum, one_mul]
  have hco2 : (u • (x, y1) + v • (x, y2)).2 = u * y1 + v * y2 := by
    simp
  rw [mem_prod, mem_Ioo, hco1, hco2]
  refine ⟨⟨hx1, hx2⟩, ⟨?_, ?_⟩⟩
  · exact lt_of_convex_combo_left hu hv hsum hy1 hy2b
  · exact lt_of_convex_combo_right hu hv hsum hy1d hy2d
end P2MHole01_4ca71249

/-- A vertical segment at x, with BOTH endpoint heights strictly between b and d, lies in the
interior strip. (Needs `b < y1 < d` and `b < y2 < d`; with only `b < y1` and `y2 < d` an
endpoint may lie outside the strip.) -/
theorem L2b_seg_in_interior {x y1 y2 a b c d : ℝ} (hx1 : a < x) (hx2 : x < c) (hy1 : b < y1)
    (hy1d : y1 < d) (hy2b : b < y2) (hy2d : y2 < d) :
    segment ℝ (x, y1) (x, y2) ⊆ Ioo a c ×ˢ Ioo b d := by
  (first | exact P2MHole01_4ca71249.solution hx1 hx2 hy1 hy1d hy2b hy2d | (apply P2MHole01_4ca71249.solution <;> assumption))

namespace P2MHole02_c8c9bd9d
theorem solution {x0 a' b' d' y1 y2 : ℝ} (hx : x0 ≠ a') :
  Disjoint (segment ℝ (x0, y1) (x0, y2)) ({a'} ×ˢ Icc b' d') := by
  rw [Set.disjoint_left]
  intro p hp
  by_contra hstrip
  rw [Set.mem_prod, Set.mem_singleton_iff] at hstrip
  have ha : p.1 = a' := hstrip.1
  have hx0 : p.1 = x0 := by
    simp only [Set.mem_setOf_eq, segment] at hp
    obtain ⟨a, b, ha', hb', hsum, heq⟩ := hp
    rw [← heq]
    simp
    have hsub : a = 1 - b := by linarith [hsum]
    rw [hsub]
    ring
  exact hx (hx0.symm.trans ha)
end P2MHole02_c8c9bd9d

/-- A vertical segment at x0 is disjoint from the vertical line {a'} × Icc b' d'
whenever x0 ≠ a'. -/
theorem L2b_seg_disjoint_line {x0 a' b' d' y1 y2 : ℝ} (hx : x0 ≠ a') :
    Disjoint (segment ℝ (x0, y1) (x0, y2)) ({a'} ×ˢ Icc b' d') := by
  (first | exact P2MHole02_c8c9bd9d.solution hx | (apply P2MHole02_c8c9bd9d.solution <;> assumption))

namespace P2MHole03_36cc34d1
theorem solution {a' x0 c y1 b' d' y2 : ℝ} (h1 : a' < x0) (h2 : x0 < c) (h3 : y1 < b') (h4 : b' < d')
  (h5 : d' < y2) : (segment ℝ (x0, y1) (x0, y2) ∩ Icc a' c ×ˢ Icc b' d').Nonempty := by
  have hb' : y1 < b' ∧ b' < y2 := ⟨h3, lt_trans h4 h5⟩
  have hden : 0 < y2 - y1 := sub_pos.mpr (lt_trans hb'.1 hb'.2)
  use (x0, b')
  constructor
  · use (y2 - b') / (y2 - y1), (b' - y1) / (y2 - y1)
    constructor
    · exact div_nonneg (sub_nonneg.mpr (le_of_lt hb'.2)) (le_of_lt hden)
    · constructor
      · exact div_nonneg (sub_nonneg.mpr (le_of_lt hb'.1)) (le_of_lt hden)
      · constructor
        · field_simp [hden.ne']
          ring
        · ext
          · simp
            field_simp [hden.ne']
            ring
          · simp
            field_simp [hden.ne']
            ring
  · exact ⟨⟨le_of_lt h1, le_of_lt h2⟩, ⟨le_rfl, le_of_lt h4⟩⟩
end P2MHole03_36cc34d1

/-- A vertical segment from height y1 to y2 meets Icc a' c × Icc b' d' when
a' < x0 < c and y1 < b' < d' < y2: the point (x0, b') lies on the segment. -/
theorem L2b_seg_meets {a' x0 c y1 b' d' y2 : ℝ} (h1 : a' < x0) (h2 : x0 < c) (h3 : y1 < b')
    (h4 : b' < d') (h5 : d' < y2) :
    (segment ℝ (x0, y1) (x0, y2) ∩ (Icc a' c ×ˢ Icc b' d')).Nonempty := by
  (first | exact P2MHole03_36cc34d1.solution h1 h2 h3 h4 h5 | (apply P2MHole03_36cc34d1.solution <;> assumption))

namespace P2MHole04_242b82b3
theorem solution : ∀ (R : Rect),
  R.a < R.c →
    R.b < R.d →
      ∀ (α : Type) (φ : Fin (sSeq (1 : ℕ)) → α),
        (∀ (i j : Fin (sSeq (1 : ℕ))),
            (interGraph fun (i : Fin (sSeq (1 : ℕ))) => seg ((fun (x : Fin (sSeq (1 : ℕ))) => L2b_seg R) i)).Adj i j →
              φ i ≠ φ j) →
          ∃ (j : Fin (pSeq (1 : ℕ))),
            (1 : ℕ) ≤
              (φ ''
                  {i : Fin (sSeq (1 : ℕ)) |
                    (seg ((fun (x : Fin (sSeq (1 : ℕ))) => L2b_seg R) i) ∩
                        probeRect R ((fun (x : Fin (pSeq (1 : ℕ))) => L2b_probe R) j)).Nonempty}).ncard := by
  intro R hac hbd α φ hφ
  have hs1 : sSeq (1 : ℕ) = 1 := rfl
  have hp1 : pSeq (1 : ℕ) = 1 := rfl
  let x0 : ℝ := L2b_segX R
  let y1 : ℝ := (5 * R.b + R.d) / 6
  let y2 : ℝ := (R.b + 5 * R.d) / 6
  let b' : ℝ := (2 * R.b + R.d) / 3
  -- The segment's endpoint heights y1, y2 straddle the probe's lower boundary b':
  -- y1 < b' < y2, so the vertical segment meets the probe's left edge x = b'.
  have hS : (seg (L2b_seg R) ∩ probeRect R (L2b_probe R)).Nonempty := by
    obtain ⟨_, ha_x0, hx0c, _, hb_y1, hb1, _⟩ := L2b_ineqs R hac hbd
    let p : ℝ × ℝ := (x0, b')
    refine ⟨p, ⟨?_, ?_⟩⟩
    · -- p lies on the segment at parameter θ = 1/4 (since (3/4)·y1 + (1/4)·y2 = b').
      rw [seg, L2b_seg, segment_eq_image]
      refine ⟨(1 : ℝ) / 4, ⟨?_, ?_⟩, ?_⟩
      · norm_num
      · norm_num
      · ext
        · simp [x0, b', p, L2b_segX, L2b_y1, L2b_y2]
          field_simp
          ring
        · simp [x0, y1, y2, b', p, L2b_segX, L2b_y1, L2b_y2]
          field_simp
          ring
    · rw [probeRect, L2b_probe]
      simp only [p, x0, b', L2b_segX]
      constructor <;> constructor <;> linarith
  have hX : {i : Fin (sSeq (1 : ℕ)) |
                (seg (L2b_seg R) ∩ probeRect R (L2b_probe R)).Nonempty}.Nonempty :=
    ⟨⟨0, by rw [hs1]; norm_num⟩, hS⟩
  refine ⟨⟨0, by rw [hp1]; norm_num⟩, ?_⟩
  have hne : (φ ''
                {i : Fin (sSeq (1 : ℕ)) |
                  (seg (L2b_seg R) ∩ probeRect R (L2b_probe R)).Nonempty}).Nonempty :=
    Set.image_nonempty.mpr hX
  have hpos : 0 < (φ ''
                {i : Fin (sSeq (1 : ℕ)) |
                  (seg (L2b_seg R) ∩ probeRect R (L2b_probe R)).Nonempty}).ncard := by
    rw [Set.ncard_pos]
    exact hne
  exact Nat.succ_le_of_lt hpos
end P2MHole04_242b82b3

-- riskiest
/-- The coloring clause of the `ProbeSystem` for the base construction: every proper
coloring uses at least 1 color on the segments meeting the probe. -/
theorem L2b_color (R : Rect) (hac : R.a < R.c) (hbd : R.b < R.d) :
    (∀ (α : Type) (φ : Fin (sSeq 1) → α),
      (∀ i j, (TriangleFreeSegments.Probes.interGraph
          (fun i => TriangleFreeSegments.Probes.seg ((fun _ => L2b_seg R) i))).Adj i j → φ i ≠ φ j) →
      ∃ j : Fin (pSeq 1), 1 ≤ (φ '' { i |
          (TriangleFreeSegments.Probes.seg ((fun _ => L2b_seg R) i) ∩
           TriangleFreeSegments.Probes.probeRect R ((fun _ => L2b_probe R) j)).Nonempty }).ncard) := by
  (first | (apply P2MHole04_242b82b3.solution <;> assumption))

namespace P2MHole05_edcd382a
theorem solution : ∀ (R : Rect),
  R.a < R.c →
    R.b < R.d →
      sSeq (1 : ℕ) = (1 : ℕ) →
        R.a < (R.a + R.c) / (2 : ℝ) →
          (R.a + R.c) / (2 : ℝ) < (R.a + (3 : ℝ) * R.c) / (4 : ℝ) →
            (R.a + (3 : ℝ) * R.c) / (4 : ℝ) < R.c →
              R.b < ((5 : ℝ) * R.b + R.d) / (6 : ℝ) →
                ((5 : ℝ) * R.b + R.d) / (6 : ℝ) < ((2 : ℝ) * R.b + R.d) / (3 : ℝ) →
                  ((2 : ℝ) * R.b + R.d) / (3 : ℝ) < (R.b + (2 : ℝ) * R.d) / (3 : ℝ) →
                    (R.b + (2 : ℝ) * R.d) / (3 : ℝ) < (R.b + (5 : ℝ) * R.d) / (6 : ℝ) →
                      (R.b + (5 : ℝ) * R.d) / (6 : ℝ) < R.d →
                        ∀ (i : Fin (sSeq (1 : ℕ))),
                          ((fun (x : Fin (sSeq (1 : ℕ))) => L2b_seg R) i).1 ≠
                            ((fun (x : Fin (sSeq (1 : ℕ))) => L2b_seg R) i).2 := by
  intro R h_ac h_bd h_sseq h_1 h_2 h_3 h_4 h_5 h_6 h_7 h_8 i h_eq
  dsimp [L2b_seg, L2b_y1, L2b_y2] at h_eq
  have h_y : (5 * R.b + R.d) / 6 = (R.b + 5 * R.d) / 6 := congrArg (fun p => p.2) h_eq
  have h_b_eq_d : R.b = R.d := by linarith
  exact h_bd.ne h_b_eq_d
end P2MHole05_edcd382a

namespace P2MHole06_f70e3b70
-- A point on the base segment has x-coordinate `L2b_segX R`
-- (both endpoints of `L2b_seg R` share that x-coordinate).
lemma segX_mem (R : Rect) (p : ℝ × ℝ) (hp : p ∈ seg (L2b_seg R)) : p.1 = L2b_segX R := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hp
  simp [L2b_seg, L2b_segX]
  rw [← add_mul, hab]
  ring

-- A point on the probe's left edge has x-coordinate `(L2b_probe R).a'`
-- (the left edge is `{a'} ×ˢ Icc b' d'`).
lemma leftEdgeX_mem (R : Rect) (p : ℝ × ℝ) (hp : p ∈ leftEdge (L2b_probe R)) :
    p.1 = (L2b_probe R).a' := by
  obtain ⟨h1, _⟩ := hp
  exact h1

theorem solution : ∀ (R : Rect),
  R.a < R.c →
    R.b < R.d →
      sSeq (1 : ℕ) = (1 : ℕ) →
        R.a < (R.a + R.c) / (2 : ℝ) →
          (R.a + R.c) / (2 : ℝ) < (R.a + (3 : ℝ) * R.c) / (4 : ℝ) →
            (R.a + (3 : ℝ) * R.c) / (4 : ℝ) < R.c →
              R.b < ((5 : ℝ) * R.b + R.d) / (6 : ℝ) →
                ((5 : ℝ) * R.b + R.d) / (6 : ℝ) < ((2 : ℝ) * R.b + R.d) / (3 : ℝ) →
                  ((2 : ℝ) * R.b + R.d) / (3 : ℝ) < (R.b + (2 : ℝ) * R.d) / (3 : ℝ) →
                    (R.b + (2 : ℝ) * R.d) / (3 : ℝ) < (R.b + (5 : ℝ) * R.d) / (6 : ℝ) →
                      (R.b + (5 : ℝ) * R.d) / (6 : ℝ) < R.d →
                        ∀ (j : Fin (pSeq (1 : ℕ))) (i : Fin (sSeq (1 : ℕ))),
                          Disjoint
                            (seg
                              ((fun (x : Fin (sSeq (1 : ℕ))) =>
                                  (((R.a + (3 : ℝ) * R.c) / (4 : ℝ), ((5 : ℝ) * R.b + R.d) / (6 : ℝ)),
                                    (R.a + (3 : ℝ) * R.c) / (4 : ℝ), (R.b + (5 : ℝ) * R.d) / (6 : ℝ)))
                                i))
                            (leftEdge
                              { a' := (R.a + R.c) / (2 : ℝ), b' := ((2 : ℝ) * R.b + R.d) / (3 : ℝ),
                                d' := (R.b + (2 : ℝ) * R.d) / (3 : ℝ) }) := by
  intro R _ _ _ _ hkey _ _ _ _ _ _ _ i
  intro _ hx ht
  intro p hp
  have hps : p ∈ seg (L2b_seg R) := hx hp
  have hpt : p ∈ leftEdge (L2b_probe R) := ht hp
  have hx0 : p.1 = L2b_segX R := segX_mem R p hps
  have hax : p.1 = (L2b_probe R).a' := leftEdgeX_mem R p hpt
  have hax' : (L2b_probe R).a' = (R.a + R.c) / (2 : ℝ) := rfl
  have hx0' : L2b_segX R = (R.a + (3 : ℝ) * R.c) / (4 : ℝ) := rfl
  have heq : (R.a + R.c) / (2 : ℝ) = (R.a + (3 : ℝ) * R.c) / (4 : ℝ) := by
    calc
      (R.a + R.c) / (2 : ℝ) = p.1 := (hax.trans hax').symm
      _ = (R.a + (3 : ℝ) * R.c) / (4 : ℝ) := hx0.trans hx0'
  linarith [hkey, heq]
end P2MHole06_f70e3b70

namespace P2MHole07_eaca3368
theorem solution (R : Rect) (hac : R.a < R.c) (hbd : R.b < R.d) (hs1 : sSeq (1 : ℕ) = (1 : ℕ))
  (h_aa' : R.a < (R.a + R.c) / (2 : ℝ)) (h_a'x : (R.a + R.c) / (2 : ℝ) < (R.a + (3 : ℝ) * R.c) / (4 : ℝ))
  (h_x0c : (R.a + (3 : ℝ) * R.c) / (4 : ℝ) < R.c) (h_bb : R.b < ((5 : ℝ) * R.b + R.d) / (6 : ℝ))
  (h_y1bp : ((5 : ℝ) * R.b + R.d) / (6 : ℝ) < ((2 : ℝ) * R.b + R.d) / (3 : ℝ))
  (h_bpdp : ((2 : ℝ) * R.b + R.d) / (3 : ℝ) < (R.b + (2 : ℝ) * R.d) / (3 : ℝ))
  (h_dpy2 : (R.b + (2 : ℝ) * R.d) / (3 : ℝ) < (R.b + (5 : ℝ) * R.d) / (6 : ℝ))
  (h_y2d : (R.b + (5 : ℝ) * R.d) / (6 : ℝ) < R.d) (j : Fin (pSeq (1 : ℕ))) (i : Fin (sSeq (1 : ℕ))) :
  ((fun (x : Fin (sSeq (1 : ℕ))) =>
          (((R.a + (3 : ℝ) * R.c) / (4 : ℝ), ((5 : ℝ) * R.b + R.d) / (6 : ℝ)), (R.a + (3 : ℝ) * R.c) / (4 : ℝ),
            (R.b + (5 : ℝ) * R.d) / (6 : ℝ)))
        i).1 ∉
    probeRect R
      { a' := (R.a + R.c) / (2 : ℝ), b' := ((2 : ℝ) * R.b + R.d) / (3 : ℝ),
        d' := (R.b + (2 : ℝ) * R.d) / (3 : ℝ) } := by
  intro h
  simp only [probeRect, Set.mem_prod, Set.mem_Icc] at h
  linarith [h_y1bp]
end P2MHole07_eaca3368

namespace P2MHole08_df43c2d9
theorem solution (R : Rect) (hac : R.a < R.c) (hbd : R.b < R.d) (hs1 : sSeq (1 : ℕ) = (1 : ℕ))
  (h_aa' : R.a < (R.a + R.c) / (2 : ℝ)) (h_a'x : (R.a + R.c) / (2 : ℝ) < (R.a + (3 : ℝ) * R.c) / (4 : ℝ))
  (h_x0c : (R.a + (3 : ℝ) * R.c) / (4 : ℝ) < R.c) (h_bb : R.b < ((5 : ℝ) * R.b + R.d) / (6 : ℝ))
  (h_y1bp : ((5 : ℝ) * R.b + R.d) / (6 : ℝ) < ((2 : ℝ) * R.b + R.d) / (3 : ℝ))
  (h_bpdp : ((2 : ℝ) * R.b + R.d) / (3 : ℝ) < (R.b + (2 : ℝ) * R.d) / (3 : ℝ))
  (h_dpy2 : (R.b + (2 : ℝ) * R.d) / (3 : ℝ) < (R.b + (5 : ℝ) * R.d) / (6 : ℝ))
  (h_y2d : (R.b + (5 : ℝ) * R.d) / (6 : ℝ) < R.d) (j : Fin (pSeq (1 : ℕ))) (i : Fin (sSeq (1 : ℕ))) :
  ((fun (x : Fin (sSeq (1 : ℕ))) =>
          (((R.a + (3 : ℝ) * R.c) / (4 : ℝ), ((5 : ℝ) * R.b + R.d) / (6 : ℝ)), (R.a + (3 : ℝ) * R.c) / (4 : ℝ),
            (R.b + (5 : ℝ) * R.d) / (6 : ℝ)))
        i).2 ∉
    probeRect R
      { a' := (R.a + R.c) / (2 : ℝ), b' := ((2 : ℝ) * R.b + R.d) / (3 : ℝ),
        d' := (R.b + (2 : ℝ) * R.d) / (3 : ℝ) } := by
  by_contra h
  simp [probeRect, mem_Icc] at h
  linarith
end P2MHole08_df43c2d9

namespace P2MHole09_ed62b0bb
theorem solution : ∀ (R : Rect),
  R.a < R.c →
    R.b < R.d →
      sSeq (1 : ℕ) = (1 : ℕ) →
        R.a < (R.a + R.c) / (2 : ℝ) →
          (R.a + R.c) / (2 : ℝ) < (R.a + (3 : ℝ) * R.c) / (4 : ℝ) →
            (R.a + (3 : ℝ) * R.c) / (4 : ℝ) < R.c →
              R.b < ((5 : ℝ) * R.b + R.d) / (6 : ℝ) →
                ((5 : ℝ) * R.b + R.d) / (6 : ℝ) < ((2 : ℝ) * R.b + R.d) / (3 : ℝ) →
                  ((2 : ℝ) * R.b + R.d) / (3 : ℝ) < (R.b + (2 : ℝ) * R.d) / (3 : ℝ) →
                    (R.b + (2 : ℝ) * R.d) / (3 : ℝ) < (R.b + (5 : ℝ) * R.d) / (6 : ℝ) →
                      (R.b + (5 : ℝ) * R.d) / (6 : ℝ) < R.d →
                        ∀ (j : Fin (pSeq (1 : ℕ))) (i j : Fin (sSeq (1 : ℕ))),
                          i ≠ j →
                            (seg
                                    ((fun (x : Fin (sSeq (1 : ℕ))) =>
                                        (((R.a + (3 : ℝ) * R.c) / (4 : ℝ), ((5 : ℝ) * R.b + R.d) / (6 : ℝ)),
                                          (R.a + (3 : ℝ) * R.c) / (4 : ℝ), (R.b + (5 : ℝ) * R.d) / (6 : ℝ)))
                                      i) ∩
                                  probeRect R
                                    { a' := (R.a + R.c) / (2 : ℝ), b' := ((2 : ℝ) * R.b + R.d) / (3 : ℝ),
                                      d' := (R.b + (2 : ℝ) * R.d) / (3 : ℝ) }).Nonempty →
                              (seg
                                      ((fun (x : Fin (sSeq (1 : ℕ))) =>
                                          (((R.a + (3 : ℝ) * R.c) / (4 : ℝ), ((5 : ℝ) * R.b + R.d) / (6 : ℝ)),
                                            (R.a + (3 : ℝ) * R.c) / (4 : ℝ), (R.b + (5 : ℝ) * R.d) / (6 : ℝ)))
                                        j) ∩
                                    probeRect R
                                      { a' := (R.a + R.c) / (2 : ℝ), b' := ((2 : ℝ) * R.b + R.d) / (3 : ℝ),
                                        d' := (R.b + (2 : ℝ) * R.d) / (3 : ℝ) }).Nonempty →
                                Disjoint
                                  (seg
                                    ((fun (x : Fin (sSeq (1 : ℕ))) =>
                                        (((R.a + (3 : ℝ) * R.c) / (4 : ℝ), ((5 : ℝ) * R.b + R.d) / (6 : ℝ)),
                                          (R.a + (3 : ℝ) * R.c) / (4 : ℝ), (R.b + (5 : ℝ) * R.d) / (6 : ℝ)))
                                      i))
                                  (seg
                                    ((fun (x : Fin (sSeq (1 : ℕ))) =>
                                        (((R.a + (3 : ℝ) * R.c) / (4 : ℝ), ((5 : ℝ) * R.b + R.d) / (6 : ℝ)),
                                          (R.a + (3 : ℝ) * R.c) / (4 : ℝ), (R.b + (5 : ℝ) * R.d) / (6 : ℝ)))
                                      j)) := by
  omega
end P2MHole09_ed62b0bb

namespace P2MHole10_7f42047c
theorem solution (R : Rect) (hac : R.a < R.c) (hbd : R.b < R.d) (hs1 : sSeq (1 : ℕ) = (1 : ℕ))
  (h_aa' : R.a < (R.a + R.c) / (2 : ℝ)) (h_a'x : (R.a + R.c) / (2 : ℝ) < (R.a + (3 : ℝ) * R.c) / (4 : ℝ))
  (h_x0c : (R.a + (3 : ℝ) * R.c) / (4 : ℝ) < R.c) (h_bb : R.b < ((5 : ℝ) * R.b + R.d) / (6 : ℝ))
  (h_y1bp : ((5 : ℝ) * R.b + R.d) / (6 : ℝ) < ((2 : ℝ) * R.b + R.d) / (3 : ℝ))
  (h_bpdp : ((2 : ℝ) * R.b + R.d) / (3 : ℝ) < (R.b + (2 : ℝ) * R.d) / (3 : ℝ))
  (h_dpy2 : (R.b + (2 : ℝ) * R.d) / (3 : ℝ) < (R.b + (5 : ℝ) * R.d) / (6 : ℝ))
  (h_y2d : (R.b + (5 : ℝ) * R.d) / (6 : ℝ) < R.d) :
  Pairwise fun (j j' : Fin (pSeq (1 : ℕ))) =>
    Disjoint (probeRect R ((fun (x : Fin (pSeq (1 : ℕ))) => L2b_probe R) j))
      (probeRect R ((fun (x : Fin (pSeq (1 : ℕ))) => L2b_probe R) j')) := by
  have hpSeq : pSeq (1 : ℕ) = 1 := by decide
  rw [hpSeq]
  intro j j' hne
  exfalso
  exact hne (Subsingleton.elim j j')
end P2MHole10_7f42047c

theorem solution (R : Rect) (hac : R.a < R.c) (hbd : R.b < R.d) :
    ∃ (e : Fin (sSeq 1) → (ℝ × ℝ) × (ℝ × ℝ)) (pr : Fin (pSeq 1) → ProbeData),
      ProbeSystem 1 R e pr := by
  have hs1 : sSeq 1 = 1 := rfl
  refine ⟨fun _ => L2b_seg R, fun _ => L2b_probe R, ?_⟩
  rcases L2b_ineqs R hac hbd with
    ⟨h_aa', h_a'x, h_x0c, h_bb, h_y1bp, h_bpdp, h_dpy2, h_y2d⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, L2b_color R hac hbd⟩
  -- non-degeneracy of the segment (same x, strictly different y)
  · (first | (apply P2MHole05_edcd382a.solution <;> assumption))
  -- the segments are pairwise distinct (one segment; Fin 1 has a single index)
  · exact fun i j _ => (Fin.eq_zero i).trans (Fin.eq_zero j).symm
  -- the segment lies in the interior of R
  · exact fun i => L2b_seg_in_interior (lt_trans h_aa' h_a'x) h_x0c h_bb
      (lt_trans (lt_trans (lt_trans h_y1bp h_bpdp) h_dpy2) h_y2d)
      (lt_trans (lt_trans (lt_trans h_bb h_y1bp) h_bpdp) h_dpy2)
      h_y2d
  -- triangle-free (no 3-clique) on a singleton index type
  · intro t ht
    rcases ht with ⟨hc, hcard⟩
    have hcard' : t.card ≤ 1 := by
      calc t.card ≤ (Finset.univ : Finset (Fin (sSeq 1))).card :=
            Finset.card_le_card (Finset.subset_univ t)
           _ = 1 := by rw [Finset.card_univ, Fintype.card_fin, hs1]
    have := (hcard : t.card = 3)
    linarith [hcard']
  -- the probe conditions
  · intro j
    simp only [L2b_probe, L2b_seg, L2b_segX, L2b_y1, L2b_y2, leftEdge, probeRect]
    refine ⟨⟨h_aa', lt_trans h_a'x h_x0c, lt_trans h_bb h_y1bp, h_bpdp, lt_trans h_dpy2 h_y2d⟩,
      ?_, ?_, ?_⟩
    -- (ii) no segment meets the left edge
    · (first | (apply P2MHole06_f70e3b70.solution <;> assumption))
    -- (iii) no endpoint of the segment lies in the probe
    · exact fun i => by
        constructor
        · (first | exact P2MHole07_eaca3368.solution R hac hbd hs1 h_aa' h_a'x h_x0c h_bb h_y1bp h_bpdp h_dpy2 h_y2d j i | (apply P2MHole07_eaca3368.solution <;> assumption))
        · (first | exact P2MHole08_df43c2d9.solution R hac hbd hs1 h_aa' h_a'x h_x0c h_bb h_y1bp h_bpdp h_dpy2 h_y2d j i | (apply P2MHole08_df43c2d9.solution <;> assumption))
    -- (iv) the segments meeting the probe are pairwise disjoint (one segment)
    · (first | (apply P2MHole09_ed62b0bb.solution <;> assumption))
  -- the probes are pairwise disjoint (one probe)
  · (first | exact P2MHole10_7f42047c.solution R hac hbd hs1 h_aa' h_a'x h_x0c h_bb h_y1bp h_bpdp h_dpy2 h_y2d | (apply P2MHole10_7f42047c.solution <;> assumption))
