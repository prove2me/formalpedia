-- Prove2me | Theorems.hex_3d.hex_c8.Thm_GlobalTheory_WeilDeligne_iSupIndep_absSpace
-- name    : GlobalTheory.WeilDeligne.iSupIndep_absSpace
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:44:35.606861+00:00
-- url     : https://prove2.me/theorems/3dc8223f-7fa0-4e8d-8f9e-5f368a9dd1d4
-- title:
--   Weil Deligne: i Sup Indep abs Space
-- statement:
--   The Weil Deligne construction uses the i Sup Indep abs Space property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsPurePairIffMonodromyFiltration.lean#L55-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsPurePairIffMonodromyFiltration.lean#L55-L61

import Mathlib
import Definitions.hex_84.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MonodromyZeroOfWeilDeligneRepClassIff
import Definitions.hex_51.hex_13.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPurePairIffMonodromyFiltration
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Module GlobalTheory.WeilDeligne
open GlobalTheory GlobalTheory.WeilDeligne

theorem GlobalTheory.WeilDeligne.iSupIndep_absSpace {V ι : Type*} [AddCommGroup V] [Module ℂ V] (f : End ℂ V) {r : ι → ℝ}
    (hr : Function.Injective r) : iSupIndep fun i => absSpace f (r i) := by sorry
