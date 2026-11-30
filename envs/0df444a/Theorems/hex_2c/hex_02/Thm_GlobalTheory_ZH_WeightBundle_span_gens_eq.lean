-- Prove2me | Theorems.hex_2c.hex_02.Thm_GlobalTheory_ZH_WeightBundle_span_gens_eq
-- name    : GlobalTheory.ZH.WeightBundle.span_gens_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:30:03.193462+00:00
-- url     : https://prove2.me/theorems/2c02b4ab-fed6-5063-8488-6ff712be661a
-- title:
--   Weight Bundle: span gens eq
-- statement:
--   The Weight Bundle construction uses the span gens eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/NsmulEqZeroOfCast.lean#L87-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/NsmulEqZeroOfCast.lean#L87-L119

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_a7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSpecializesIsLocalization
import Definitions.hex_69.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_MemSpanRowsOfForallValuationRing
import Definitions.hex_f7.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NsmulEqZeroOfCast
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.WeightBundle
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (S : ThetaSys o Ω)
variable (M : RatModel o Ω)

theorem GlobalTheory.ZH.WeightBundle.span_gens_eq [IsDomain o] {U₀ : M.Z.Opens} (hA : S.admitted M U₀) (z : M.Z) (hT : S.IsoFree (S.TT M z))
    (hF : ∀ c, S.FF (S.TT M z) c ≠ 0) {ξ : M.Z} (hξ : ξ ∈ U₀) :
    Submodule.span (M.O ξ) (gens S M z) =
      Submodule.span (M.O ξ) (Set.range fun i => Pi.single i (1 : Ω)) := by sorry
