-- Prove2me | Theorems.hex_44.hex_e6.Thm_GlobalTheory_CuspCharLattice_isLattice_dualZ_idealMul
-- name    : GlobalTheory.CuspCharLattice.isLattice_dualZ_idealMul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:36:54.16992+00:00
-- url     : https://prove2.me/theorems/44e6dcec-8779-513f-bd91-8244e296b1e1
-- title:
--   Cusp Char Lattice: is Lattice dual Z ideal Mul
-- statement:
--   The Cusp Char Lattice construction uses the is Lattice dual Z ideal Mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/IsLatticeDualZIdealMul.lean#L97-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/IsLatticeDualZIdealMul.lean#L97-L124

import Mathlib
import Definitions.hex_27.hex_26.Def_Formalism_SharpRestriction_Divisibility_WeightFamilies
import Definitions.hex_d3.hex_61.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_CuspFormNormData
import Definitions.hex_62.hex_89.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsLatticeDualZIdealMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Formalism.BasicNotions GlobalTheory.IndefiniteRowSideFullHecke.TotallyPositiveExponents GlobalTheory.IndefiniteRowSideFullHecke.CuspFormFieldDegree
open GlobalTheory GlobalTheory.CuspCharLattice
variable {R : Ranks} {H : Host R} {n : ℕ}

theorem GlobalTheory.CuspCharLattice.isLattice_dualZ_idealMul (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 H.E)) H.E) (h𝔞 : 𝔞 ≠ 0)
    (N : Submodule (𝓞 H.E) (V H n)) (hN : N.FG)
    (hs : ∀ v : V H n, ∃ d : 𝓞 H.E, d ≠ 0 ∧ d • v ∈ N) :
    Submodule.IsLattice H.E (dualZ (idealMul 𝔞 N)) := by sorry
