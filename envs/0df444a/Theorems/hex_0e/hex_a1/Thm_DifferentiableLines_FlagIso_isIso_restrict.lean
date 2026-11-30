-- Prove2me | Theorems.hex_0e.hex_a1.Thm_DifferentiableLines_FlagIso_isIso_restrict
-- name    : DifferentiableLines.FlagIso.isIso_restrict
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T09:53:15.103227+00:00
-- url     : https://prove2.me/theorems/0ea1ed96-1bb2-40fc-931e-8a85105c07c3
-- title:
--   Flag Iso: is Iso restrict
-- statement:
--   The Flag Iso construction uses the is Iso restrict property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/ProjectiveValuations/IsIsoOfIntegral.lean#L12-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/ProjectiveValuations/IsIsoOfIntegral.lean#L12-L24

import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_30.hex_45.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_MulLeftCompOfPullbackPointEquivMul
import Definitions.hex_2b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BijectiveAlgebraMapIntegralClosureOfBirational
import Definitions.hex_bb.hex_83.Def_Development_WeilBound_CoreStatements_ProjectiveValuations_IsIsoOfIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace ReciprocityTheory.ChartRestriction.G.Geo.Tor
open DifferentiableLines DifferentiableLines.FlagIso

theorem DifferentiableLines.FlagIso.isIso_restrict {X Z : Scheme.{0}} (f : X ⟶ Z) [IsProper f] [IsReduced Z] (O : Z.Opens)
    (mono : ∀ (W : Scheme.{0}) (a a' : W ⟶ X), (∀ w, f (a w) ∈ O) → a ≫ f = a' ≫ f → a = a')
    (surj : ∀ z ∈ O, ∃ x, f x = z) : IsIso (f ∣_ O) := by sorry
