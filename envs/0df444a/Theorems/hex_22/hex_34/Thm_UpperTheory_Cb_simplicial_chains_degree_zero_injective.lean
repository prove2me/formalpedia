-- Prove2me | Theorems.hex_22.hex_34.Thm_UpperTheory_Cb_simplicial_chains_degree_zero_injective
-- name    : UpperTheory.Cb.simplicial_chains_degree_zero_injective
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T23:46:19.97015+00:00
-- url     : https://prove2.me/theorems/2234fa2c-8b17-590c-84b8-41cb62eff5eb
-- title:
--   Cb: simplicial chains degree zero injective
-- statement:
--   The Cb construction uses the simplicial chains degree zero injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/SimplicialChainsDegreeZeroInjective.lean#L170-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/SimplicialChainsDegreeZeroInjective.lean#L170-L202

import Mathlib
import Definitions.hex_4d.hex_ca.Def_Development_EtaleCohomology_EtaleSheaves_FiltrationLevelBase
import Definitions.hex_d2.hex_79.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_SimplicialChainsDegreeZeroInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits CochainComplex CochainComplex.HomComplex
open CategoryTheory Limits AlgebraicGeometry Opposite Simplicial CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
  LateralTheory.E.LeafGhostCut LateralTheory.E.DiscLvlPf UpperTheory.Cb.ConeApexLifts

theorem UpperTheory.Cb.simplicial_chains_degree_zero_injective :
    LateralTheory.E.t_E3Cut.Coprod → LateralTheory.E.FiltrationLevelBase.Step0 := by sorry
