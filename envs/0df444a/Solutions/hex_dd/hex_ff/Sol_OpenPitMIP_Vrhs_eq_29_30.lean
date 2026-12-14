-- Prove2me | solution 1 for OpenPitMIP.Vrhs.eq_29_30
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:13:10.151067+00:00
-- url     : https://prove2.me/submissions/d53a3be5-61b2-4976-bba7-5d8ae820d6db

import Mathlib
import Definitions.hex_b4.hex_c3.Def_OpenPitMIP_Vrhs_Setting

open OpenPitMIP.Vrhs OpenPitMIP.Vrhs.PCPSPC

theorem solution {B D C : Type} [Fintype B] [Fintype D] [Fintype C] [DecidableEq C] {T m : ℕ}
    (I : PCPSPC B D C T m) (hI : I.Standing) (κ : OpenPitMIP.UltPit.Integrality)
    (x : C → Fin T → ℝ) (y : B → D → Fin T → ℝ) (hxy : I.Feasible κ x y) :
    (∀ (c : C) (b : B) (d : D) (t : Fin T),
      I.clu b ∈ I.rcl c \ {c} → cum x c t < 1 → y b d t = 0) ∧
    (∀ (b : B) (d : D) (t : Fin T), y b d t ≤ cum x (I.clu b) t) := by
  classical
  obtain ⟨hbal, _, hprec, _, hy, hint⟩ := hxy
  have hx (c : C) (t : Fin T) : 0 ≤ x c t := by
    obtain ⟨b, rfl⟩ := hI.clu_surjective c
    rw [hbal]
    exact Finset.sum_nonneg fun d _ => hy b d t
  have hterm (c : C) (s t : Fin T) (hs : s ≤ t) : x c s ≤ cum x c t :=
    Finset.single_le_sum (fun u _ => hx c u) (Finset.mem_Iic.mpr hs)
  have h30 (b : B) (d : D) (t : Fin T) : y b d t ≤ cum x (I.clu b) t := by
    apply le_trans _ (hterm (I.clu b) t t le_rfl)
    rw [hbal]
    exact Finset.single_le_sum (fun e _ => hy b e t) (Finset.mem_univ d)
  refine ⟨?_, h30⟩
  let _ : IsStrictOrder C I.cprec := hI.strictOrder
  let _ := partialOrderOfSO I.cprec
  let _ : LocallyFiniteOrder C := Fintype.toLocallyFiniteOrder
  -- On one cover, a positive cumulative extraction forces the predecessor to reach one.
  have step (a z : C) (haz : a ⋖ z) (t : Fin T) (hz : 0 < cum x z t) :
      1 ≤ cum x a t := by
    have harc : I.arc z a := by
      refine ⟨haz.1, ?_⟩
      rintro ⟨k, hak, hkz⟩
      exact haz.2 hak hkz
    cases κ with
    | F =>
      apply le_trans _ (hprec z a harc t)
      unfold cum at hz
      obtain ⟨s, hs, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz.ne'
      have hone : x z s = 1 := (hint z s).resolve_left hne
      exact hone.ge.trans (hterm z s t (Finset.mem_Iic.mp hs))
    | P => exact (hint z a harc t hz).ge
  have chain {a z : C} (path : Relation.TransGen (· ⋖ ·) a z) :
      ∀ t, 0 < cum x z t → 1 ≤ cum x a t := by
    induction path with
    | single h => exact step _ _ h
    | tail _ h ih =>
      intro t hz
      exact ih t (lt_of_lt_of_le zero_lt_one (step _ _ h t hz))
  intro c b d t hmem hlt
  obtain ⟨hr, hne⟩ := Finset.mem_sdiff.mp hmem
  simp only [rcl, Finset.mem_filter, Finset.mem_univ, true_and] at hr
  have hltClu : c < I.clu b :=
    hr.resolve_left (fun e => hne (Finset.mem_singleton.mpr e))
  refine le_antisymm (le_of_not_gt fun hpos => ?_) (hy b d t)
  exact hlt.not_ge (chain (transGen_covBy_of_lt hltClu) t (hpos.trans_le (h30 b d t)))
