-- Prove2me | Theorems.hex_28.hex_7a.Thm_P2M_PositivityTheory_KB_BlockInvariants_FourierAssembly_fT_perm__d70cc2d00e15
-- name    : P2M_PositivityTheory_KB_BlockInvariants_FourierAssembly_fT_perm__d70cc2d00e15
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T16:26:12.489488+00:00
-- url     : https://prove2.me/theorems/287acb98-b26b-553a-9593-d3d19a18db75
-- title:
--   P2 M Positivity Theory KB Block Invariants Fourier Assembly f T perm  d70cc2d00e15: P2 M Positivity Theory KB Block Invariants Fourier Assembly f T perm  d70cc2d00e15
-- statement:
--   The P2 M Positivity Theory KB Block Invariants Fourier Assembly f T perm  d70cc2d00e15 construction uses the P2 M Positivity Theory KB Block Invariants Fourier Assembly f T perm  d70cc2d00e15 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PermutationSigns/FFTAsm.lean#L52-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PermutationSigns/FFTAsm.lean#L52-L84

import Definitions.hex_e5.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PStab
import Definitions.hex_e2.hex_ef.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_FFTAsm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.BlockInvariants
open PositivityTheory.KB.BlockInvariants.FourierAssembly
variable {L : Type} [Field L] [NumberField L] {N q : ℕ}
open Classical

theorem P2M_PositivityTheory_KB_BlockInvariants_FourierAssembly_fT_perm__d70cc2d00e15 (σ : Equiv.Perm (Fin q)) (w : Fin q → InfinitePlace L) (Y : Fin q → HS L N) :
    fT (perm' (m := N) σ w) Y = tmC σ w Y := by sorry

alias «PositivityTheory».«KB».«BlockInvariants».«FourierAssembly».«fT_perm'» := P2M_PositivityTheory_KB_BlockInvariants_FourierAssembly_fT_perm__d70cc2d00e15
