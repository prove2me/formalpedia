-- Prove2me | Theorems.hex_2b.hex_c2.Thm_GlobalTheory_T_injective_of_finite_of_ringKrullDim_eq_localDomain
-- name    : GlobalTheory.T.injective_of_finite_of_ringKrullDim_eq_localDomain
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T14:11:50.825486+00:00
-- url     : https://prove2.me/theorems/2bc2d9e8-78af-51a7-8517-981287f1c255
-- title:
--   T: injective of finite of ring Krull Dim eq local Domain
-- statement:
--   The T construction uses the injective of finite of ring Krull Dim eq local Domain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InjectiveOfFiniteOfRingKrullDimEqLocalDomainStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InjectiveOfFiniteOfRingKrullDimEqLocalDomainStatement.lean#L6-L7

import Mathlib
import Definitions.hex_6a.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveOfFiniteOfRingKrullDimEqLocalDomain
import Mathlib
import Definitions.hex_80.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveOfFiniteOfRingKrullDimEqLocalDomainStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.injective_of_finite_of_ringKrullDim_eq_localDomain : ∀ (B R : Type) [CommRing B] [IsDomain B] [IsLocalRing B] [IsNoetherianRing B] [CommRing R] [IsLocalRing R] (ψ : B →+* R), ψ.Finite → ringKrullDim R = ringKrullDim B → Function.Injective ψ := by sorry
