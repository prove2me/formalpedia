-- Prove2me | Theorems.hex_38.hex_40.Thm_GlobalTheory_CuspQuot_isKFinL2_map
-- name    : GlobalTheory.CuspQuot.isKFinL2_map
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T01:04:27.511537+00:00
-- url     : https://prove2.me/theorems/3840f083-8fa5-5d9b-b74f-964b76e0f588
-- title:
--   Cusp Quot: is KFin L2 map
-- statement:
--   The Cusp Quot construction uses the is KFin L2 map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasCuspImageOfSplitInvariant.lean#L52-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasCuspImageOfSplitInvariant.lean#L52-L65

import Mathlib
import Definitions.hex_26.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChiDetSplitCentre
import Definitions.hex_e9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfMemWeakIn
import Definitions.hex_50.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCuspImageOfSplitInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.L2.Host
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.UnitaryBC GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CuspQuot
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
variable {μ : Measure (GA E a)} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]

theorem GlobalTheory.CuspQuot.isKFinL2_map {P : L2 (latticeGL E a) μ →L[ℂ] L2 (latticeGL E a) μ}
    (hP : ∀ g F, P (R (latticeGL E a) μ g F) = R (latticeGL E a) μ g (P F)) {F : L2 (latticeGL E a) μ}
    (h : IsKFinL2 μ F) : IsKFinL2 μ (P F) := by sorry
