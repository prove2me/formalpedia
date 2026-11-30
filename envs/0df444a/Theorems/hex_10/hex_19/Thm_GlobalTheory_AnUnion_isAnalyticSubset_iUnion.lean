-- Prove2me | Theorems.hex_10.hex_19.Thm_GlobalTheory_AnUnion_isAnalyticSubset_iUnion
-- name    : GlobalTheory.AnUnion.isAnalyticSubset_iUnion
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:25:33.674102+00:00
-- url     : https://prove2.me/theorems/101984d3-84a1-4f47-94b3-26ce7ddd7af9
-- title:
--   An Union: is Analytic Subset i Union
-- statement:
--   The An Union construction uses the is Analytic Subset i Union property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IrreducibleAnalyticInFiniteUnion.lean#L46-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IrreducibleAnalyticInFiniteUnion.lean#L46-L51

import Mathlib
import Definitions.hex_fe.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedOfIsAnalyticSubset
import Definitions.hex_ad.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleAnalyticInFiniteUnion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.AnUnion
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.LogResInt
variable {d : ℕ} {X : Type} [TopologicalSpace X]

theorem GlobalTheory.AnUnion.isAnalyticSubset_iUnion {A : FinHolAtlas d X} : ∀ (r : ℕ) (Zs : Fin r → Set X),
    (∀ i, A.IsAnalyticSubset (Zs i)) → A.IsAnalyticSubset (⋃ i, Zs i)
  := by sorry
