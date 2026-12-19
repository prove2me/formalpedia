-- Prove2me | solution 1 for ReputationExit.cstarZero_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T14:44:32.383736+00:00
-- url     : https://prove2.me/submissions/b4360bf3-38c1-43c5-9721-e90ba7aeb7b5

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime

set_option autoImplicit false

namespace ReputationExit.T8

open MeasureTheory Set Filter Topology

lemma commitmentSet_sub (G : RegimeGame) (ς : ℝ) : G.commitmentSet ς ⊆ Icc 0 G.cmax := by
  rintro c ⟨x, -, rfl⟩
  exact x.2

lemma seq_tendsto (ς0 : ℝ) (hς0 : 0 < ς0) :
    Tendsto (fun n : ℕ => ς0 / ((n : ℝ) + 2)) atTop (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, Eventually.of_forall (fun n => ?_)⟩
  · have h : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
      tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
    simpa using h.const_div_atTop ς0
  · exact div_pos hς0 (by positivity)

end ReputationExit.T8

namespace ReputationExit

open MeasureTheory Set Filter Topology

/-- **`c*(0)` is a nonempty subset of `[0, \bar c]`** (p. 21: "That `c*(0)` is nonempty follows
from a compactness argument, noting `c*(ς)` is well-defined and nonempty for each `ς`"): if the
commitment sets `c*(ς)` are nonempty for all small `ς > 0`, then the set `c*(0)` of subsequential
limits of selections is nonempty, and every element of it lies in `[0, \bar c]`. -/
theorem cstarZero_nonempty_main (G : RegimeGame) (ς0 : ℝ) (hς0 : 0 < ς0)
    (hne : ∀ ς ∈ Ioo 0 ς0, (G.commitmentSet ς).Nonempty) :
    G.cstarZero.Nonempty ∧ G.cstarZero ⊆ Icc 0 G.cmax := by
  constructor
  · set ςn : ℕ → ℝ := fun n => ς0 / ((n : ℝ) + 2) with hςn
    have hmem : ∀ n, ςn n ∈ Ioo 0 ς0 := by
      intro n
      have h2 : (1 : ℝ) < (n : ℝ) + 2 := by have := n.cast_nonneg (α := ℝ); linarith
      refine ⟨div_pos hς0 (by linarith), ?_⟩
      rw [hςn, div_lt_iff₀ (by linarith)]
      nlinarith
    choose cn hcn using fun n => hne (ςn n) (hmem n)
    obtain ⟨a, -, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq
      (fun n => T8.commitmentSet_sub G (ςn n) (hcn n))
    refine ⟨a, ςn ∘ φ, cn ∘ φ, ?_, fun k => hcn (φ k), hlim⟩
    exact (T8.seq_tendsto ς0 hς0).comp hφ.tendsto_atTop
  · rintro c ⟨ςn, cn, -, hcn, hlim⟩
    exact isClosed_Icc.mem_of_tendsto hlim
      (Eventually.of_forall (fun k => T8.commitmentSet_sub G (ςn k) (hcn k)))

end ReputationExit

open ReputationExit MeasureTheory Set Filter Topology in
theorem solution (G : RegimeGame) (ς0 : ℝ) (hς0 : 0 < ς0)
    (hne : ∀ ς ∈ Ioo 0 ς0, (G.commitmentSet ς).Nonempty) :
    G.cstarZero.Nonempty ∧ G.cstarZero ⊆ Icc 0 G.cmax :=
  ReputationExit.cstarZero_nonempty_main G ς0 hς0 hne
