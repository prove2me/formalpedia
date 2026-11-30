-- Prove2me | Theorems.hex_36.hex_70.Thm_PositivityTheory_KB_PrimeModuloFree_le_lev
-- name    : PositivityTheory.KB.PrimeModuloFree.le_lev
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T16:39:39.952522+00:00
-- url     : https://prove2.me/theorems/36703057-44bb-57b8-aacc-33f2a2f02adf
-- title:
--   Prime Modulo Free: le lev
-- statement:
--   The Prime Modulo Free construction uses the le lev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/TensorPrimeModuli/SBStarOf.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/TensorPrimeModuli/SBStarOf.lean#L23-L25

import Definitions.hex_ca.hex_fd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_SBStar
import Definitions.hex_ca.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PrimitiveDiscriminants_IsPrimCmap
import Mathlib
import Definitions.hex_b4.hex_52.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_TensorPrimeModuli_ExistsNsmulEqZeroOfTmul
import Definitions.hex_a4.hex_20.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_TensorPrimeModuli_SBStarOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.InfinitePlace Matrix UpperTheory.V.KT UpperTheory.V.KL
open scoped TensorProduct
open PositivityTheory PositivityTheory.KB
open PositivityTheory.KB.PrimeModuloFree
open LargePrimeDiscriminant

theorem PositivityTheory.KB.PrimeModuloFree.le_lev {l : ℕ} (hl : 0 < l) (n : ℕ) : ∀ t, n ≤ lev l n t
  := by sorry
