-- Prove2me | Theorems.hex_03.hex_96.Thm_GlobalTheory_ExtValueGroup_log_adicAbv
-- name    : GlobalTheory.ExtValueGroup.log_adicAbv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T18:39:17.546277+00:00
-- url     : https://prove2.me/theorems/0396ee80-690c-53ad-97a1-ff3b02a84781
-- title:
--   Ext Value Group: log adic Abv
-- statement:
--   The Ext Value Group construction uses the log adic Abv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LogAbsoluteValueRational.lean#L51-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LogAbsoluteValueRational.lean#L51-L58

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_d1.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LogAbsoluteValueRational
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.ProjVar GlobalTheory.TrueGeo Formalism.BasicNotions
open GlobalTheory GlobalTheory.ExtValueGroup

theorem GlobalTheory.ExtValueGroup.log_adicAbv {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (a : F) (ha : a ≠ 0) :
    ∃ z : ℤ, Real.log (NumberField.HeightOneSpectrum.adicAbv F v a) =
      (z : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ) := by sorry
