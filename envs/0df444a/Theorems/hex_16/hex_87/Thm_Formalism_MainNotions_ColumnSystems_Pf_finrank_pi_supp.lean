-- Prove2me | Theorems.hex_16.hex_87.Thm_Formalism_MainNotions_ColumnSystems_Pf_finrank_pi_supp
-- name    : Formalism.MainNotions.ColumnSystems.Pf.finrank_pi_supp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:06:06.922778+00:00
-- url     : https://prove2.me/theorems/1687c01f-ee04-569e-8fe7-5169bbf7b237
-- title:
--   Pf: finrank pi supp
-- statement:
--   The Pf construction uses the finrank pi supp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/TotalDegreeEplus.lean#L66-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/TotalDegreeEplus.lean#L66-L100

import Definitions.hex_8e.hex_5c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ExtendedStatementOfParts
import Definitions.hex_d0.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_KeptFin
import Definitions.hex_45.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_TotalDegreeEplus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial

theorem Formalism.MainNotions.ColumnSystems.Pf.finrank_pi_supp {K β V : Type*} [Field K] [AddCommGroup V] [Module K V] (M : β → Submodule K V)
    (F : Finset β) (h : ∀ b, b ∉ F → M b = ⊥) (hf : ∀ b ∈ F, Module.Finite K (M b)) :
    Module.finrank K (Submodule.pi Set.univ M) = ∑ b ∈ F, Module.finrank K (M b) := by sorry
