-- Prove2me | Theorems.hex_10.hex_db.Thm_GlobalTheory_support_log_max_one_adicAbv_subset
-- name    : GlobalTheory.support_log_max_one_adicAbv_subset
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T18:39:35.978123+00:00
-- url     : https://prove2.me/theorems/10db73b1-5607-510a-9ef0-5f4fadde9db0
-- title:
--   Global Theory: support log max one adic Abv subset
-- statement:
--   The Global Theory construction uses the support log max one adic Abv subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteSupportSumLogMaxOneAdicAbv.lean#L9-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteSupportSumLogMaxOneAdicAbv.lean#L9-L25

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_9f.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteSupportSumLogMaxOneAdicAbv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Cartier GlobalTheory.ProjVar Formalism.BasicNotions GlobalTheory.TrueGeo
open GlobalTheory

theorem GlobalTheory.support_log_max_one_adicAbv_subset (F : Type) [Field F] [NumberField F] (c : F) :
    (Function.support fun v : HeightOneSpectrum (𝓞 F) =>
      Real.log (max 1 (NumberField.HeightOneSpectrum.adicAbv F v c))) ⊆
      HeightOneSpectrum.Support (𝓞 F) c := by sorry
