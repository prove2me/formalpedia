-- Prove2me | solution 1 for LipStableCA.claim_4_14
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T09:00:08.548945+00:00
-- url     : https://prove2.me/submissions/9683d933-e11e-4a3a-9ca6-91fc3c57a238

import Definitions.hex_e0.hex_c9.Def_LipStableCA_hardProfile
import Mathlib.Tactic
set_option maxHeartbeats 1000000

namespace LipStableCA

/-- **Claim 4.14.** Afshinmehr, Koutsoupias, *Lipschitz Stable Combinatorial Auctions*, STOC 2027 submission (manuscript sha256 c5e4c53f…), p.18. **Formalization Note.** an arbitrary map `z` with the property of Claim 4.13 (`IsCodeMap`): every such `z` serves the construction; existence is Claim 4.13 itself. -/
theorem _root_.solution {m : ℕ} (hm : 32 ≤ m) (z : CodeMap m) (hz : IsCodeMap z) (b b' : Code m)
    (hb : b ≠ b') :
    l1Dist (goodAlloc z b) (goodAlloc z b') = 4 * (hammingDist (z b) (z b') : ℝ) ∧
      (pairCount m : ℝ) < 4 * (hammingDist (z b) (z b') : ℝ)  := by
  classical
  set k := LipStableCA.pairCount m with hk
  have km : 2 * k ≤ m := by rw [hk]; unfold LipStableCA.pairCount; omega
  set pos : (Fin k → Bool) → Fin k → Fin m := fun x l => ⟨2 * l.1 + (if x l then 1 else 0), by
    have := l.2; split_ifs <;> omega⟩ with hpos
  have bundle : ∀ c, LipStableCA.codeBundle z c = Finset.univ.image (pos (z c)) := by
    intro c
    ext j
    unfold LipStableCA.codeBundle
    rw [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨_, l, h⟩
      exact ⟨l, Finset.mem_univ _, Fin.ext h.symm⟩
    · rintro ⟨l, _, h⟩
      exact ⟨Finset.mem_univ _, l, (congrArg Fin.val h).symm⟩
  have inj : ∀ x, Function.Injective (pos x) := by
    intro x a b h
    have := congrArg Fin.val h
    simp only [hpos] at this
    apply Fin.ext
    split_ifs at this <;> omega
  have eqpos : ∀ (x y : Fin k → Bool) (a b : Fin k), pos x a = pos y b → a = b ∧ x a = y b := by
    intro x y a b h
    have := congrArg Fin.val h
    simp only [hpos] at this
    have ab : a = b := by
      apply Fin.ext
      split_ifs at this <;> omega
    refine ⟨ab, ?_⟩
    subst ab
    cases hx : x a <;> cases hy : y a <;> simp [hx, hy] at this <;> rfl
  have diff : ∀ x y : Fin k → Bool, (Finset.univ.image (pos x) \ Finset.univ.image (pos y)).card = hammingDist x y := by
    intro x y
    have e : Finset.univ.image (pos x) \ Finset.univ.image (pos y) = (Finset.univ.filter (fun l => x l ≠ y l)).image (pos x) := by
      ext j
      rw [Finset.mem_sdiff, Finset.mem_image, Finset.mem_image, Finset.mem_image]
      constructor
      · rintro ⟨⟨l, _, rfl⟩, h⟩
        refine ⟨l, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun c => h ⟨l, Finset.mem_univ _, ?_⟩⟩, rfl⟩
        apply Fin.ext
        simp only [hpos, c]
      · rintro ⟨l, hl, rfl⟩
        refine ⟨⟨l, Finset.mem_univ _, rfl⟩, ?_⟩
        rintro ⟨l', _, h⟩
        obtain ⟨a, b⟩ := eqpos _ _ _ _ h
        rw [a] at b
        exact (Finset.mem_filter.1 hl).2 b.symm
    rw [e, Finset.card_image_of_injective _ (inj x)]
    rfl
  have sd : ∀ A B : Finset (Fin m), ∑ j, |(if j ∈ A then (1:ℝ) else 0) - (if j ∈ B then (1:ℝ) else 0)|
      = (A \ B).card + (B \ A).card := by
    intro A B
    have t : ∀ j, |(if j ∈ A then (1:ℝ) else 0) - (if j ∈ B then (1:ℝ) else 0)|
        = (if j ∈ A \ B then (1:ℝ) else 0) + (if j ∈ B \ A then (1:ℝ) else 0) := by
      intro j
      by_cases a : j ∈ A <;> by_cases b : j ∈ B <;> simp [a, b]
    rw [Finset.sum_congr rfl (fun j _ => t j), Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole,
      Finset.filter_univ_mem, Finset.filter_univ_mem]
  have part1 : ∑ j, |(if j ∈ LipStableCA.codeBundle z b then (1:ℝ) else 0) - (if j ∈ LipStableCA.codeBundle z b' then (1:ℝ) else 0)|
      = 2 * (hammingDist (z b) (z b') : ℝ) := by
    rw [sd, bundle, bundle, diff, diff, hammingDist_comm (z b') (z b)]
    ring
  have part2 : ∑ j, |(if j ∈ Finset.univ \ LipStableCA.codeBundle z b then (1:ℝ) else 0) - (if j ∈ Finset.univ \ LipStableCA.codeBundle z b' then (1:ℝ) else 0)|
      = 2 * (hammingDist (z b) (z b') : ℝ) := by
    rw [← part1]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    by_cases a : j ∈ LipStableCA.codeBundle z b <;> by_cases c : j ∈ LipStableCA.codeBundle z b' <;> simp [a, c]
  refine ⟨?_, ?_⟩
  · unfold LipStableCA.l1Dist
    rw [Fin.sum_univ_two]
    have e0 : ∀ j, |LipStableCA.incidence (LipStableCA.goodAlloc z b) 0 j - LipStableCA.incidence (LipStableCA.goodAlloc z b') 0 j|
        = |(if j ∈ LipStableCA.codeBundle z b then (1:ℝ) else 0) - (if j ∈ LipStableCA.codeBundle z b' then (1:ℝ) else 0)| := fun _ => rfl
    have e1 : ∀ j, |LipStableCA.incidence (LipStableCA.goodAlloc z b) 1 j - LipStableCA.incidence (LipStableCA.goodAlloc z b') 1 j|
        = |(if j ∈ Finset.univ \ LipStableCA.codeBundle z b then (1:ℝ) else 0) - (if j ∈ Finset.univ \ LipStableCA.codeBundle z b' then (1:ℝ) else 0)| := fun _ => rfl
    simp only [e0, e1]
    rw [part1, part2]; ring
  · have h := hz b b' hb
    linarith


end LipStableCA

