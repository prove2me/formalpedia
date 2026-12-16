-- Prove2me | Theorems.hex_38.hex_7f.Thm_GlobalTheory_PrimeTrait_exists_cdvr_of_localization_atPrime
-- name    : GlobalTheory.PrimeTrait.exists_cdvr_of_localization_atPrime
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:19:58.367249+00:00
-- url     : https://prove2.me/theorems/387f06d6-2fa6-58f9-8950-df1d23f93e2c
-- title:
--   Prime Trait: exists cdvr of localization at Prime
-- statement:
--   The Prime Trait construction uses the exists cdvr of localization at Prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsCompleteDvrOfLocalization.lean#L10-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsCompleteDvrOfLocalization.lean#L10-L38

import Mathlib
import Definitions.hex_a4.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TraitOrdOfTraitOrdPt
import Definitions.hex_21.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RangeAlgebraMapEqIInfDiscreteValuationSubring
import Definitions.hex_1f.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCompleteDvrOfLocalization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef GlobalTheory.Cartier
open GlobalTheory GlobalTheory.PrimeTrait

theorem GlobalTheory.PrimeTrait.exists_cdvr_of_localization_atPrime :
    ∀ {R : Type} [CommRing R] [IsDomain R] [CharZero R] (Q : Ideal R) [Q.IsPrime], IsDiscreteValuationRing (Localization.AtPrime Q) → ∃ (W : Type) (_ : CommRing W) (_ : IsDomain W) (_ : IsLocalRing W) (ϖ : W) (g : R →+* W), CDvr W ∧ Irreducible ϖ ∧ Function.Injective g ∧ (∀ r, r ∉ Q → IsUnit (g r)) ∧ ∃ π ∈ Q, Associated (g π) ϖ := by sorry
