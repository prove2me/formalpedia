-- Prove2me | solution 1 for ModularHypQEC.eq_S64
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:06:48.577312+00:00
-- url     : https://prove2.me/submissions/e770de11-0434-4fe4-bc97-562bde1a041c

import Mathlib
import Definitions.hex_c6.hex_b4.Def_ModularHypQEC_ColourCodeSurface
import Theorems.hex_55.hex_be.Thm_ModularHypQEC_eq_S63

set_option autoImplicit false

noncomputable section

open scoped BigOperators

open ModularHypQEC

namespace S64Aux

open ColourTriangulation

lemma zmod2_eq_of_add_eq_zero : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide

lemma zmod2_four : ∀ a b c d : ZMod 2, a + b + c + d = 0 → c + b = a + d := by decide

lemma zmod2_cancel : ∀ x y : ZMod 2, x + y + y = x := by decide

lemma zmod2_three : ∀ a b c d : ZMod 2, a + b + c + d = 0 → c + b + a = d := by decide

/-- Three distinct colours `C, C + 1, C + 2` exhaust `Fin 3`. -/
lemma colours3 (C : Fin 3) :
    C ≠ C + 1 ∧ C ≠ C + 2 ∧ C + 1 ≠ C + 2 ∧ (∀ c : Fin 3, c = C ∨ c = C + 1 ∨ c = C + 2) ∧
    (∀ g : Fin 3 → ZMod 2, ∑ c, g c = g C + g (C + 1) + g (C + 2)) := by
  fin_cases C <;> refine ⟨by decide, by decide, by decide, by decide, fun g => ?_⟩ <;>
    simp [Fin.sum_univ_three] <;> ring

variable (T : ColourTriangulation)

/-- Around a vertex `v`, the edges of colour `c ≠ col v` of the triangles at `v` are counted
twice (each such edge lies in exactly two triangles, both at `v`), so their sum vanishes. -/
lemma star_sum_zero (hS2 : ∀ f c, T.ecol (T.fe f c) = c)
    (hS3 : ∀ f c c', c' ≠ c → T.ev (T.fe f c) c' = T.fv f c')
    (hS4 : ∀ e, (Finset.univ.filter fun f => T.fe f (T.ecol e) = e).card = 2)
    (α : T.E → ZMod 2) (v : T.V) (c : Fin 3) (hvc : T.vcol v ≠ c) :
    ∑ f ∈ T.star v, α (T.fe f c) = 0 := by
  classical
  unfold ColourTriangulation.star
  rw [Finset.sum_filter]
  rw [← Finset.sum_fiberwise Finset.univ (fun f => T.fe f c)
    (fun f => if T.fv f (T.vcol v) = v then α (T.fe f c) else 0)]
  refine Finset.sum_eq_zero fun e _ => ?_
  have hin : ∀ f ∈ Finset.univ.filter (fun f => T.fe f c = e),
      (if T.fv f (T.vcol v) = v then α (T.fe f c) else 0) =
        (if T.ev e (T.vcol v) = v then α e else 0) := by
    intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    have := hS3 f c (T.vcol v) hvc
    rw [hf] at this
    rw [← this, hf]
  rw [Finset.sum_congr rfl hin, Finset.sum_const, nsmul_eq_mul]
  by_cases hce : T.ecol e = c
  · have h2 := hS4 e
    rw [hce] at h2
    rw [h2, ZMod.natCast_self, zero_mul]
  · have h0 : (Finset.univ.filter fun f => T.fe f c = e) = ∅ := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro hf
      apply hce
      rw [← hf, hS2]
    rw [h0, Finset.card_empty, Nat.cast_zero, zero_mul]

/-- The string operator `X^α_C` has trivial syndrome. -/
lemma Hmul_string (hS2 : ∀ f c, T.ecol (T.fe f c) = c)
    (hS3 : ∀ f c c', c' ≠ c → T.ev (T.fe f c) c' = T.fv f c')
    (hS4 : ∀ e, (Finset.univ.filter fun f => T.fe f (T.ecol e) = e).card = 2)
    (α : T.E → ZMod 2) (hcyc : ∀ f, ∑ c, α (T.fe f c) = 0) (C : Fin 3) :
    T.Hmul (fun f => α (T.fe f C)) = 0 := by
  obtain ⟨hC01, hC02, hC12, hall, hsum⟩ := colours3 C
  funext v
  show ∑ f ∈ T.star v, α (T.fe f C) = 0
  by_cases hv : T.vcol v = C
  · have hcyc' : ∀ f, α (T.fe f C) = α (T.fe f (C + 1)) + α (T.fe f (C + 2)) := by
      intro f
      have h := hcyc f
      rw [hsum] at h
      exact zmod2_eq_of_add_eq_zero _ _ (by rw [← add_assoc]; exact h)
    simp only [hcyc', Finset.sum_add_distrib]
    rw [star_sum_zero T hS2 hS3 hS4 α v (C + 1) (by rw [hv]; exact hC01),
      star_sum_zero T hS2 hS3 hS4 α v (C + 2) (by rw [hv]; exact hC02), add_zero]
  · exact star_sum_zero T hS2 hS3 hS4 α v C hv

/-- The string operator `X^α_C` has weight at most `2|α_C|`. -/
lemma hw_string (hS2 : ∀ f c, T.ecol (T.fe f c) = c)
    (hS4 : ∀ e, (Finset.univ.filter fun f => T.fe f (T.ecol e) = e).card = 2)
    (α : T.E → ZMod 2) (C : Fin 3) :
    T.hw (fun f => α (T.fe f C)) ≤ 2 * T.colourEdges α C := by
  classical
  unfold ColourTriangulation.hw ColourTriangulation.colourEdges
  set s := Finset.univ.filter fun f => α (T.fe f C) ≠ 0 with hs
  set t := Finset.univ.filter fun e => α e ≠ 0 ∧ T.ecol e = C with ht
  have himg : s.image (fun f => T.fe f C) ⊆ t := by
    intro e he
    simp only [Finset.mem_image, hs, Finset.mem_filter, Finset.mem_univ, true_and] at he
    obtain ⟨f, hf, rfl⟩ := he
    simp only [ht, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hf, hS2 f C⟩
  calc s.card ≤ 2 * (s.image (fun f => T.fe f C)).card := by
        apply Finset.card_le_mul_card_image
        intro e _
        calc (s.filter fun f => T.fe f C = e).card
            ≤ (Finset.univ.filter fun f => T.fe f (T.ecol e) = e).card := by
              apply Finset.card_le_card
              intro f hf
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
              obtain ⟨-, hfe⟩ := hf
              rw [← hfe, hS2]
          _ = 2 := hS4 e
    _ ≤ 2 * t.card := Nat.mul_le_mul_left 2 (Finset.card_le_card himg)

/-- The string operator `X^α_C` of a homologically non-trivial cycle `α` of `T` is not a product
of stabilizers: otherwise `α` would be the coboundary of a set of vertices of `T△`, i.e. a
boundary of `T`. -/
lemma string_nontrivial (hS1 : ∀ f c, T.vcol (T.fv f c) = c)
    (hS3 : ∀ f c c', c' ≠ c → T.ev (T.fe f c) c' = T.fv f c')
    (hS4 : ∀ e, (Finset.univ.filter fun f => T.fe f (T.ecol e) = e).card = 2)
    (hS5 : ∀ v f f', T.fv f (T.vcol v) = v → T.fv f' (T.vcol v) = v →
      Relation.ReflTransGen
        (fun g g' => T.fv g (T.vcol v) = v ∧ ∃ c, c ≠ T.vcol v ∧ g ≠ g' ∧ T.fe g c = T.fe g' c)
        f f')
    (hConn : T.Connected)
    (α : T.E → ZMod 2) (hcyc : ∀ f, ∑ c, α (T.fe f c) = 0)
    (hnb : ¬ T.dualComplex.IsBoundary α) (C : Fin 3) :
    (fun f => α (T.fe f C)) ∉ T.stabSpan := by
  classical
  intro hmem
  apply hnb
  obtain ⟨hC01, hC02, hC12, hall, hsum⟩ := colours3 C
  rw [ColourTriangulation.stabSpan, Submodule.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨a, ha⟩ := hmem
  -- the stabilizer expansion on each triangle
  have hxf : ∀ f, α (T.fe f C) = ∑ c, a (T.fv f c) := by
    intro f
    have h1 := congrFun ha f
    rw [Finset.sum_apply] at h1
    rw [← h1]
    simp only [Pi.smul_apply, smul_eq_mul, ColourTriangulation.checkRow,
      ColourTriangulation.star, Finset.mem_filter, Finset.mem_univ, true_and, mul_ite, mul_one,
      mul_zero]
    rw [← Finset.sum_filter]
    have hset : (Finset.univ.filter fun v => T.fv f (T.vcol v) = v) =
        (Finset.univ : Finset (Fin 3)).image (T.fv f) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro h; exact ⟨T.vcol v, h⟩
      · rintro ⟨c, rfl⟩; rw [hS1]
    rw [hset, Finset.sum_image]
    intro c _ c' _ h
    have := congrArg T.vcol h
    rwa [hS1, hS1] at this
  -- Step 1: `a` is constant on the vertices of colour `C`
  have hadj : ∀ f g, T.Adjacent f g → a (T.fv f C) = a (T.fv g C) := by
    rintro f g ⟨-, c0, hc0⟩
    by_cases h : c0 = C
    · rw [h] at hc0
      have e1 : T.fv f (C + 1) = T.fv g (C + 1) := by
        rw [← hS3 f C (C + 1) (Ne.symm hC01), ← hS3 g C (C + 1) (Ne.symm hC01), hc0]
      have e2 : T.fv f (C + 2) = T.fv g (C + 2) := by
        rw [← hS3 f C (C + 2) (Ne.symm hC02), ← hS3 g C (C + 2) (Ne.symm hC02), hc0]
      have hf := hxf f
      have hg := hxf g
      rw [hsum] at hf hg
      rw [hc0, hg, e1, e2] at hf
      exact (add_right_cancel (add_right_cancel hf)).symm
    · rw [← hS3 f c0 C (Ne.symm h), ← hS3 g c0 C (Ne.symm h), hc0]
  have hconst : ∀ f g, a (T.fv f C) = a (T.fv g C) := by
    intro f g
    induction hConn f g with
    | refl => rfl
    | tail _ hab ih => exact ih.trans (hadj _ _ hab)
  set κ : ZMod 2 := if h : Nonempty T.F then a (T.fv (Classical.choice h) C) else 0 with hκ
  have hκf : ∀ f, a (T.fv f C) = κ := by
    intro f
    rw [hκ, dif_pos ⟨f⟩]
    exact hconst _ _
  -- the values on the two other colours
  set bnc : T.V → ZMod 2 := fun v => a v + if T.vcol v = C + 1 then κ else 0 with hbnc
  have K1 : ∀ f, α (T.fe f C) = bnc (T.fv f (C + 1)) + bnc (T.fv f (C + 2)) := by
    intro f
    rw [hxf f, hsum, hκf f]
    simp only [hbnc, hS1, if_neg (Ne.symm hC12), ite_true, add_zero]
    ring
  -- the value on a vertex of colour `C`, computed from any triangle at it
  set β : T.F → ZMod 2 := fun f => α (T.fe f (C + 1)) + bnc (T.fv f (C + 2)) with hβ
  have K2step : ∀ g1 g2, (∃ c, c ≠ C ∧ g1 ≠ g2 ∧ T.fe g1 c = T.fe g2 c) → β g1 = β g2 := by
    rintro g1 g2 ⟨c, hcC, -, hc⟩
    rcases hall c with h | h | h
    · exact absurd h hcC
    · rw [h] at hc
      have e2 : T.fv g1 (C + 2) = T.fv g2 (C + 2) := by
        rw [← hS3 g1 (C + 1) (C + 2) (Ne.symm hC12), ← hS3 g2 (C + 1) (C + 2) (Ne.symm hC12), hc]
      simp only [hβ, hc, e2]
    · rw [h] at hc
      have e1 : T.fv g1 (C + 1) = T.fv g2 (C + 1) := by
        rw [← hS3 g1 (C + 2) (C + 1) hC12, ← hS3 g2 (C + 2) (C + 1) hC12, hc]
      have key : ∀ g, β g = bnc (T.fv g (C + 1)) + α (T.fe g (C + 2)) := by
        intro g
        have hc' := hcyc g
        rw [hsum, K1 g] at hc'
        exact zmod2_four _ _ _ _ hc'
      rw [key g1, key g2, e1, hc]
  have K2 : ∀ f g, T.fv f C = T.fv g C → β f = β g := by
    intro f g hfg
    have hrt := hS5 (T.fv f C) f g (by rw [hS1]) (by rw [hS1]; exact hfg.symm)
    simp only [hS1] at hrt
    clear hfg
    induction hrt with
    | refl => rfl
    | tail _ hstep ih => exact ih.trans (K2step _ _ hstep.2)
  set b : T.V → ZMod 2 := fun v => if T.vcol v = C then
      (if h : ∃ f, T.fv f C = v then β (Classical.choose h) else 0) else bnc v with hb
  have K3 : ∀ f, b (T.fv f C) = β f := by
    intro f
    have h : ∃ g, T.fv g C = T.fv f C := ⟨f, rfl⟩
    rw [hb]
    dsimp only
    rw [if_pos (hS1 f C), dif_pos h]
    exact K2 _ _ (Classical.choose_spec h)
  have K4 : ∀ v, T.vcol v ≠ C → b v = bnc v := by
    intro v hv
    rw [hb]
    dsimp only
    rw [if_neg hv]
  -- `α` is the coboundary of `b`
  refine ⟨b, ?_⟩
  funext e
  change ∑ v, (∑ c : Fin 3, if c ≠ T.ecol e ∧ T.ev e c = v then (1 : ZMod 2) else 0) * b v = α e
  have hsimp : (∑ v, (∑ c : Fin 3, if c ≠ T.ecol e ∧ T.ev e c = v then (1 : ZMod 2) else 0) *
      b v) = ∑ c : Fin 3, if c ≠ T.ecol e then b (T.ev e c) else 0 := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [ite_mul, one_mul, zero_mul]
    by_cases hc : c ≠ T.ecol e
    · rw [if_pos hc, Finset.sum_eq_single (T.ev e c)]
      · rw [if_pos ⟨hc, rfl⟩]
      · intro x _ hx
        rw [if_neg]
        rintro ⟨-, h⟩
        exact hx h.symm
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hc]
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [if_neg]
      rintro ⟨h, -⟩
      exact hc h
  rw [hsimp]
  obtain ⟨f, hf⟩ : ∃ f, T.fe f (T.ecol e) = e := by
    have h2 := hS4 e
    have hpos := Nat.lt_of_lt_of_eq (by norm_num : 0 < 2) h2.symm
    obtain ⟨f, hf⟩ := Finset.card_pos.mp hpos
    exact ⟨f, by simpa using hf⟩
  have hev : ∀ c, c ≠ T.ecol e → T.ev e c = T.fv f c := by
    intro c hc
    have := hS3 f (T.ecol e) c hc
    rw [hf] at this
    exact this
  have hsum' : (∑ c : Fin 3, if c ≠ T.ecol e then b (T.ev e c) else 0) =
      ∑ c : Fin 3, if c ≠ T.ecol e then b (T.fv f c) else 0 := by
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hc : c ≠ T.ecol e
    · rw [if_pos hc, if_pos hc, hev c hc]
    · rw [if_neg hc, if_neg hc]
  rw [hsum', hsum]
  conv_rhs => rw [← hf]
  rcases hall (T.ecol e) with h | h | h
  · rw [h]
    rw [if_neg (not_not.mpr rfl), if_pos (Ne.symm hC01), if_pos (Ne.symm hC02),
      K4 _ (by rw [hS1]; exact Ne.symm hC01), K4 _ (by rw [hS1]; exact Ne.symm hC02), K1 f,
      zero_add]
  · rw [h]
    rw [if_pos hC01, if_neg (not_not.mpr rfl), if_pos (Ne.symm hC12), K3 f,
      K4 _ (by rw [hS1]; exact Ne.symm hC02), add_zero, hβ]
    exact zmod2_cancel _ _
  · rw [h]
    rw [if_pos hC02, if_pos hC12, if_neg (not_not.mpr rfl), K3 f,
      K4 _ (by rw [hS1]; exact Ne.symm hC01), add_zero, hβ]
    dsimp only
    have hc' := hcyc f
    rw [hsum, K1 f] at hc'
    exact zmod2_three _ _ _ _ hc'

end S64Aux

open S64Aux in
/-- **Eq. (S64)** (Section S10 B), arXiv:2610.03682v1, SI p. 79 (PDF 98).

For the colour code on a connected three-coloured triangulation of a closed orientable surface
of genus `≥ 1`: `d_res ≤ d ≤ d_string`, with `d` the X distance (S59) and `d_string` the minimum
over homologically non-trivial cycles `α` of `T` and colours `C` of `2|α_C|` (S55). -/
theorem solution (T : ColourTriangulation) (hT : T.IsColourCodeSurface) : T.dres ≤ T.xDistance ∧ T.xDistance ≤ T.dstring := by
  refine ⟨eq_S63 T hT, ?_⟩
  obtain ⟨⟨hS1, hS2, hS3, hS4, hS5⟩, hConn, -, -⟩ := hT
  unfold ColourTriangulation.dstring
  refine le_iInf fun α => le_iInf fun hα => le_iInf fun hnb => le_iInf fun C => ?_
  have hcyc : ∀ f, ∑ c, α (T.fe f c) = 0 := by
    intro f
    have h := congrFun hα f
    change ∑ e, (∑ c : Fin 3, if T.fe f c = e then (1 : ZMod 2) else 0) * α e = 0 at h
    rw [← h]
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp [ite_mul]
  have hnt := string_nontrivial T hS1 hS3 hS4 hS5 hConn α hcyc hnb C
  have hx0 : (fun f => α (T.fe f C)) ≠ 0 := fun h => hnt (h ▸ Submodule.zero_mem _)
  have hHx := Hmul_string T hS2 hS3 hS4 α hcyc C
  have hw := hw_string T hS2 hS4 α C
  calc T.xDistance ≤ (T.hw (fun f => α (T.fe f C)) : ℕ∞) := by
        unfold ColourTriangulation.xDistance
        exact iInf_le_of_le _ (iInf_le_of_le hx0 (iInf_le_of_le hHx (iInf_le _ hnt)))
    _ ≤ ((2 * T.colourEdges α C : ℕ) : ℕ∞) := by exact_mod_cast hw
