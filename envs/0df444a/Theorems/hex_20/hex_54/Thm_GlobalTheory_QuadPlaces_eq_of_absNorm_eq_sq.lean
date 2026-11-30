-- Prove2me | Theorems.hex_20.hex_54.Thm_GlobalTheory_QuadPlaces_eq_of_absNorm_eq_sq
-- name    : GlobalTheory.QuadPlaces.eq_of_absNorm_eq_sq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:31:18.284942+00:00
-- url     : https://prove2.me/theorems/2054e51e-5f0a-5c0d-9db0-505d2cf42ec6
-- title:
--   Quad Places: eq of abs Norm eq sq
-- statement:
--   The Quad Places construction uses the eq of abs Norm eq sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EqOfAbsNormEqSq.lean#L16-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EqOfAbsNormEqSq.lean#L16-L36

import Mathlib
import Definitions.hex_d1.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousConjFin
import Definitions.hex_c1.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqIffConjPl
import Definitions.hex_51.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EqOfAbsNormEqSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.QuadPlaces

theorem GlobalTheory.QuadPlaces.eq_of_absNorm_eq_sq {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
    [IsGalois K M] (h2 : Module.finrank K M = 2) (w w' : HeightOneSpectrum (𝓞 M))
    (hN : Ideal.absNorm w.asIdeal = Ideal.absNorm (w.under (𝓞 K)).asIdeal ^ 2)
    (hw' : w'.under (𝓞 K) = w.under (𝓞 K)) : w' = w := by sorry
