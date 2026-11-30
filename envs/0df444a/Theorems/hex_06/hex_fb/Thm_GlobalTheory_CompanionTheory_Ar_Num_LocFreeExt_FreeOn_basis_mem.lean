-- Prove2me | Theorems.hex_06.hex_fb.Thm_GlobalTheory_CompanionTheory_Ar_Num_LocFreeExt_FreeOn_basis_mem
-- name    : GlobalTheory.CompanionTheory.Ar.Num.LocFreeExt.FreeOn.basis_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:46:50.470725+00:00
-- url     : https://prove2.me/theorems/06fbfab2-2916-5704-ab97-584ece54ad3e
-- title:
--   Free On: basis mem
-- statement:
--   The Free On construction uses the basis mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/SumMemLoc.lean#L51-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/SumMemLoc.lean#L51-L58

import Mathlib
import Definitions.hex_8d.hex_29.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_FlagMinor
import Definitions.hex_76.hex_55.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SumMemLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.LocFreeExt
variable {o Ω : Type*} [CommRing o] [Field Ω] [Algebra o Ω]
variable {E : Type*} [AddCommGroup E] [Module Ω E]

theorem GlobalTheory.CompanionTheory.Ar.Num.LocFreeExt.FreeOn.basis_mem {R : Subalgebra o Ω} {f : Ω} {L : AddSubgroup E} {r : ℕ} {b : Fin r → E}
    (h : FreeOn R f L b) (q : Fin r) : ∃ n : ℕ, f ^ n • b q ∈ L := by sorry
