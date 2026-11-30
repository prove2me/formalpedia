-- Prove2me | Theorems.hex_10.hex_cf.Thm_GlobalTheory_MatrixLatticeIndex_card_lattice_quot_ideal
-- name    : GlobalTheory.MatrixLatticeIndex.card_lattice_quot_ideal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:50:51.679248+00:00
-- url     : https://prove2.me/theorems/10cf9c19-3631-5655-96d4-3a5ca149768d
-- title:
--   Matrix Lattice Index: card lattice quot ideal
-- statement:
--   The Matrix Lattice Index construction uses the card lattice quot ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CardLatticeQuotIdeal.lean#L93-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CardLatticeQuotIdeal.lean#L93-L95

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f6.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_PolarLatticePairs
import Definitions.hex_84.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaLatticePointMemThetaLatticeOfAdelic
import Definitions.hex_2c.hex_b8.Def_Formalism_LocalToGlobal_CMDeterminantIdeals_CMIdealValuations_AbsNormEqRelIndexMul
import Definitions.hex_6a.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardLatticeQuotIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.IndefiniteRowSideFullHecke.PolarLatticePairs
open scoped Pointwise
noncomputable section
open GlobalTheory.NormSum.MovedLattice GlobalTheory.MatrixLatticeIndex

theorem GlobalTheory.MatrixLatticeIndex.card_lattice_quot_ideal : ∀ (D : D7) (cc : Ideal (𝓞 D.host.K)) (a d : ℕ) (q : Ideal (𝓞 D.host.E)), cc ≠ ⊥ → q ≠ ⊥ → Nat.card (lat0 D cc a d ⧸ (latQ D cc a d q).addSubgroupOf (lat0 D cc a d)) = Ideal.absNorm q ^ (a * d) := by sorry
