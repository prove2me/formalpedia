-- Prove2me | solution 1 for PositivityTheory.KB.BlockInvariants.ComplexBlocks.blk_E
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:29:01.480999+00:00
-- url     : https://prove2.me/submissions/a9387055-16d0-4a37-9c1a-b84e05fe5e9b

import Definitions.hex_e5.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PStab
import Definitions.hex_29.hex_9b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_BlkConjTranspose

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix UpperTheory.V.KT UpperTheory.V.KL
open Classical
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.BlockInvariants PositivityTheory.KB.BlockInvariants.ComplexBlocks
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
variable {q : ℕ}
namespace PositivityTheory.KB.BlockInvariants.ComplexBlocks
theorem _root_.solution (p p' : Ix (InfinitePlace L) N) (hp : p.1 = p'.1) (x y : Ix (InfinitePlace L) N) :
    blk (fun w => if w = p.1 then Matrix.of (fun a b => if a = p.2 ∧ b = p'.2 then (1 : ℂ) else 0) else 0) x y =
      if x = p ∧ y = p' then 1 else 0 := by
  rcases x with ⟨xw, xa⟩
  rcases y with ⟨yw, ya⟩
  rcases p with ⟨pw, pa⟩
  rcases p' with ⟨pw', pa'⟩
  simp only at hp
  subst hp
  simp only [blk, of_apply, Prod.mk.injEq]
  by_cases h1 : xw = yw
  · subst h1
    by_cases h2 : xw = pw
    · subst h2; simp
    · simp [h2]
  · rw [if_neg h1, if_neg]
    rintro ⟨⟨h2, -⟩, h3, -⟩
    exact h1 (h2.trans h3.symm)
end PositivityTheory.KB.BlockInvariants.ComplexBlocks
