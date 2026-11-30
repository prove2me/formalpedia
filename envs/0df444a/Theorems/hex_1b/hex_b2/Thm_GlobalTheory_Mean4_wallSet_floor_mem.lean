-- Prove2me | Theorems.hex_1b.hex_b2.Thm_GlobalTheory_Mean4_wallSet_floor_mem
-- name    : GlobalTheory.Mean4.wallSet_floor_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:44:24.535801+00:00
-- url     : https://prove2.me/theorems/1bb29cf4-1f59-56ad-b7d5-9f21be32cc4c
-- title:
--   Mean4: wall Set floor mem
-- statement:
--   The Mean4 construction uses the wall Set floor mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalPointsDenseInWall.lean#L10-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalPointsDenseInWall.lean#L10-L45

import Mathlib
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_74.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalPointsDenseInWall
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4
open GlobalTheory GlobalTheory.Mean4

theorem GlobalTheory.Mean4.wallSet_floor_mem {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ} (j : ℕ) (τ₀ : ι) (hN : 0 < N) (m : ℕ)
    (hm : 0 < m) (u : ι → Fin N → ℝ) (hu : u ∈ wallSet (N := N) j τ₀ (1 / (4 * (N : ℝ)))) :
    (fun τ i => ((⌊(4 * (N : ℝ) * m) * u τ i⌋ : ℤ) : ℝ) / (4 * (N : ℝ) * m)) ∈
      wallSet (N := N) j τ₀ (1 / (4 * (N : ℝ))) := by sorry
