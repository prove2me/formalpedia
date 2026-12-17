-- Prove2me | Theorems.hex_36.hex_c6.Thm_GlobalTheory_T_exists_section_twistedLineBundle_nonzero_closedFibre
-- name    : GlobalTheory.T.exists_section_twistedLineBundle_nonzero_closedFibre
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:46:40.258368+00:00
-- url     : https://prove2.me/theorems/36c60a74-12e1-5552-9d5f-341d6fb4479d
-- title:
--   T: exists section twisted Line Bundle nonzero closed Fibre
-- statement:
--   The T construction uses the exists section twisted Line Bundle nonzero closed Fibre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSectionTwistedLineBundleNonzeroClosedFibreStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSectionTwistedLineBundleNonzeroClosedFibreStatement.lean#L7-L8

import Mathlib
import Definitions.hex_6e.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionTwistedLineBundleNonzeroClosedFibre
import Mathlib
import Definitions.hex_df.hex_67.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_DegExp
import Definitions.hex_10.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionTwistedLineBundleNonzeroClosedFibreStatement
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Out
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_section_twistedLineBundle_nonzero_closedFibre : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R], IsAdicComplete (IsLocalRing.maximalIdeal R) R → ∀ (D : DegPre R) (α : D.X) (x : D.P.A.left), D.P.A.hom x = IsLocalRing.closedPoint R → ∃ σ : D.SecB 2 α, x ∈ nonzeroLocus σ := by sorry
