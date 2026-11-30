-- Prove2me | Theorems.hex_03.hex_1e.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ringKrullDim_stalk_fromSpec
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.ringKrullDim_stalk_fromSpec
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T09:56:01.281731+00:00
-- url     : https://prove2.me/theorems/031e824a-73e1-46b3-bbc8-c5bc6ee9e943
-- title:
--   Flat: ring Krull Dim stalk from Spec
-- statement:
--   The Flat construction uses the ring Krull Dim stalk from Spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SurjectiveOfDualHomomorphismKernelKilled.lean#L33-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SurjectiveOfDualHomomorphismKernelKilled.lean#L33-L41

import Mathlib
import Definitions.hex_aa.hex_92.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SurjectiveOfDualHomomorphismKernelKilled
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat

theorem GlobalTheory.CompanionTheory.Ar.Flat.ringKrullDim_stalk_fromSpec {Z : Scheme.{0}} {U : Z.Opens} (hU : IsAffineOpen U)
    (P : PrimeSpectrum Γ(Z, U)) :
    ringKrullDim (Z.presheaf.stalk (hU.fromSpec P)) = P.asIdeal.height := by sorry
