-- Prove2me | Theorems.hex_17.hex_26.Thm_UpperTheory_Gal_Mod_generic_fibre_eqv_of_smooth_of_normal_local_domain
-- name    : UpperTheory.Gal.Mod.generic_fibre_eqv_of_smooth_of_normal_local_domain
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T10:37:43.010364+00:00
-- url     : https://prove2.me/theorems/17263f6b-54b1-52ce-b8da-6d7588184f23
-- title:
--   Mod: generic fibre eqv of smooth of normal local domain
-- statement:
--   The Mod construction uses the generic fibre eqv of smooth of normal local domain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/BasicOpenSections/GenericFibreEqvOfSmoothOfNormalLocalDomain.lean#L6-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/BasicOpenSections/GenericFibreEqvOfSmoothOfNormalLocalDomain.lean#L6-L28

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_0a.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyEquivalenceBasicProperties
import Definitions.hex_7d.hex_d5.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_BasicOpenSections_GenericFibreEqvOfSmoothOfNormalLocalDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC

theorem UpperTheory.Gal.Mod.generic_fibre_eqv_of_smooth_of_normal_local_domain : GlobalTheory.EtC.E3 → ∀ (q : ℕ) [NeZero q] (T : Type) [CommRing T] [IsDomain T] [IsLocalRing T], AIC T → IsUnit (q : T) → ∀ (L : Type) [Field L] [Algebra T L] [IsFractionRing T L] {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of T)) [Smooth p] (i : ℤ), Eqv _ (sch.map (pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap T L))))) (tw q i) := by sorry
