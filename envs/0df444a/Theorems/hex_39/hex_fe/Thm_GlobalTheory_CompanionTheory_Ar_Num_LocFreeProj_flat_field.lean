-- Prove2me | Theorems.hex_39.hex_fe.Thm_GlobalTheory_CompanionTheory_Ar_Num_LocFreeProj_flat_field
-- name    : GlobalTheory.CompanionTheory.Ar.Num.LocFreeProj.flat_field
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:54:37.349852+00:00
-- url     : https://prove2.me/theorems/39fea85f-8c8e-5c74-b1de-0929c44912b2
-- title:
--   Loc Free Proj: flat field
-- statement:
--   The Loc Free Proj construction uses the flat field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/LocallyFreeOfFiniteProjective.lean#L56-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/LocallyFreeOfFiniteProjective.lean#L56-L62

import Mathlib
import Definitions.hex_8d.hex_29.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_FlagMinor
import Definitions.hex_e2.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeOfFiniteProjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.LocFreeProj
open GlobalTheory.CompanionTheory.Ar.Num TensorProduct

theorem GlobalTheory.CompanionTheory.Ar.Num.LocFreeProj.flat_field {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (R : Subalgebra o Ω) :
    Module.Flat R Ω := by sorry
