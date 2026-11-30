-- Prove2me | Theorems.hex_1f.hex_dc.Thm_PositivityTheory_Xgn_KernelLatticeBaseChange_mem_char
-- name    : PositivityTheory.Xgn.KernelLatticeBaseChange.mem_char
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:57:43.192127+00:00
-- url     : https://prove2.me/theorems/1fdc9416-4457-5574-828b-7bc220577a8b
-- title:
--   Kernel Lattice Base Change: mem char
-- statement:
--   The Kernel Lattice Base Change construction uses the mem char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/KernelLatticeBaseChange.lean#L117-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/KernelLatticeBaseChange.lean#L117-L126

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_3b.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeFiniteProjectiveBaseChange
import Definitions.hex_57.hex_ec.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_KernelLatticeBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.KernelLatticeBaseChange
variable {Ω C : Type} [Field Ω] [Field C] [Algebra Ω C]
variable {F : Type} [Zero F] {n : ℕ}

theorem PositivityTheory.Xgn.KernelLatticeBaseChange.mem_char {χ : F → Ω} {i : Fin n} {g : (Fin n → F) → Ω} :
    g ∈ charSub χ i ↔ ∃ c : Ω, c • (fun x : Fin n → F => χ (x i)) - g ∈ vanSub Ω F n ((i : ℕ) + 1) := by sorry
