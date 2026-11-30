-- Prove2me | solution 1 for KallMayerSLP.ValueOfInfo.lpValue_measurable
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:43:44.767298+00:00
-- url     : https://prove2.me/submissions/0c5c6a44-c3c0-4853-b9e8-c9868e353ef2

import Mathlib

open MeasureTheory Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace KMM

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

noncomputable def lpV (M : Matrix ι κ ℝ) (d : κ → ℝ) (z : ι → ℝ) : EReal :=
  sInf ((fun y : κ → ℝ => ((d ⬝ᵥ y : ℝ) : EReal)) '' {y | 0 ≤ y ∧ M *ᵥ y = z})

theorem lpV_measurable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (M : X → Matrix ι κ ℝ) (d : X → κ → ℝ) (z : X → ι → ℝ)
    (hM : Continuous M) (hd : Continuous d) (hz : Continuous z) :
    Measurable (fun x => lpV (M x) (d x) (z x)) := by
  -- closed pieces
  have hC : ∀ (n : ℕ) (s : ℝ), IsClosed {x | ∃ y ∈ Set.Icc (0 : κ → ℝ) (fun _ => (n : ℝ)),
      M x *ᵥ y = z x ∧ d x ⬝ᵥ y ≤ s} := by
    intro n s
    set K := Set.Icc (0 : κ → ℝ) (fun _ => (n : ℝ))
    haveI : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
    have hS : IsClosed {p : X × K | M p.1 *ᵥ (p.2 : κ → ℝ) = z p.1 ∧
        d p.1 ⬝ᵥ (p.2 : κ → ℝ) ≤ s} := by
      apply IsClosed.inter
      · exact isClosed_eq ((hM.comp continuous_fst).matrix_mulVec
          (continuous_subtype_val.comp continuous_snd)) (hz.comp continuous_fst)
      · exact isClosed_le ((hd.comp continuous_fst).dotProduct
          (continuous_subtype_val.comp continuous_snd)) continuous_const
    have := isClosedMap_fst_of_compactSpace _ hS
    convert this using 1
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_image, Prod.exists, exists_and_right, exists_eq_right]
    constructor
    · rintro ⟨y, hy, h1, h2⟩; exact ⟨⟨y, hy⟩, h1, h2⟩
    · rintro ⟨y, h1, h2⟩; exact ⟨y.1, y.2, h1, h2⟩
  apply measurable_of_Iio
  intro t
  have heq : (fun x => lpV (M x) (d x) (z x)) ⁻¹' Set.Iio t =
      ⋃ (n : ℕ), ⋃ s ∈ {s : ℚ | ((s : ℝ) : EReal) < t},
        {x | ∃ y ∈ Set.Icc (0 : κ → ℝ) (fun _ => (n : ℝ)),
          M x *ᵥ y = z x ∧ d x ⬝ᵥ y ≤ (s : ℝ)} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_iUnion, Set.mem_setOf_eq, exists_prop]
    constructor
    · intro hx
      unfold lpV at hx
      obtain ⟨_, ⟨y, ⟨hy0, hyz⟩, rfl⟩, hlt⟩ := sInf_lt_iff.1 hx
      obtain ⟨s, hs1, hs2⟩ := EReal.lt_iff_exists_rat_btwn.1 hlt
      refine ⟨⌈∑ k, y k⌉₊, s, hs2, y, ⟨hy0, fun k => ?_⟩, hyz, ?_⟩
      · exact le_trans (Finset.single_le_sum (fun j _ => hy0 j) (Finset.mem_univ k))
          (Nat.le_ceil _)
      · exact (EReal.coe_lt_coe_iff.1 hs1).le
    · rintro ⟨n, s, hs, y, hy, hyz, hle⟩
      calc lpV (M x) (d x) (z x) ≤ ((d x ⬝ᵥ y : ℝ) : EReal) := sInf_le ⟨y, ⟨hy.1, hyz⟩, rfl⟩
        _ ≤ ((s : ℝ) : EReal) := EReal.coe_le_coe_iff.2 hle
        _ < t := hs
  rw [heq]
  refine MeasurableSet.iUnion fun n => MeasurableSet.biUnion (Set.to_countable _) fun s _ => ?_
  exact (hC n s).measurableSet

end KMM

theorem solution {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : X → Matrix ι κ ℝ) (d : X → κ → ℝ) (z : X → ι → ℝ)
    (hM : Continuous M) (hd : Continuous d) (hz : Continuous z) :
    Measurable (fun x => sInf ((fun y : κ → ℝ => ((d x ⬝ᵥ y : ℝ) : EReal)) ''
      {y | 0 ≤ y ∧ M x *ᵥ y = z x})) :=
  KMM.lpV_measurable M d z hM hd hz
