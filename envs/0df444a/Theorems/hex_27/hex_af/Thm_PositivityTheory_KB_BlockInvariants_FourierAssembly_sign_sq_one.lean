-- Prove2me | Theorems.hex_27.hex_af.Thm_PositivityTheory_KB_BlockInvariants_FourierAssembly_sign_sq_one
-- name    : PositivityTheory.KB.BlockInvariants.FourierAssembly.sign_sq_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T16:26:14.351506+00:00
-- url     : https://prove2.me/theorems/27afb69b-a211-5465-917d-ff3f730032e2
-- title:
--   Fourier Assembly: sign sq one
-- statement:
--   The Fourier Assembly construction uses the sign sq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PermutationSigns/FFTAsm.lean#L86-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PermutationSigns/FFTAsm.lean#L86-L88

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

theorem PositivityTheory.KB.BlockInvariants.FourierAssembly.sign_sq_one (π : Equiv.Perm (Fin q)) :
    ((Equiv.Perm.sign π : ℤ) : ℝ) * ((Equiv.Perm.sign π : ℤ) : ℝ) = 1 := by sorry
