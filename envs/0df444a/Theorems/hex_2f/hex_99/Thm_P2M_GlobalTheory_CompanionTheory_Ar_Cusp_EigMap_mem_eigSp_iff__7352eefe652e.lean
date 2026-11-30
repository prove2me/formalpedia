-- Prove2me | Theorems.hex_2f.hex_99.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Cusp_EigMap_mem_eigSp_iff__7352eefe652e
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_Cusp_EigMap_mem_eigSp_iff__7352eefe652e
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:47:39.632233+00:00
-- url     : https://prove2.me/theorems/2f99f2f0-7896-5e59-bf10-8ccc27c061b0
-- title:
--   P2 M Global Theory Companion Theory Ar Cusp Eig Map mem eig Sp iff  7352eefe652e: P2 M Global Theory Companion Theory Ar Cusp Eig Map mem eig Sp iff  7352eefe652e
-- statement:
--   The P2 M Global Theory Companion Theory Ar Cusp Eig Map mem eig Sp iff  7352eefe652e construction uses the P2 M Global Theory Companion Theory Ar Cusp Eig Map mem eig Sp iff  7352eefe652e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/EigenComponentMapCompat.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/EigenComponentMapCompat.lean#L12-L14

import Mathlib
import Definitions.hex_8c.hex_b9.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ExistsIntSmulIsAdicIntegralInTensorBasis
import Definitions.hex_64.hex_92.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenComponentMapCompat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.EigMap
open GlobalTheory.CompanionTheory.Ar
variable {k V O : Type} [Field k] [AddCommGroup V] [Module k V] [CommRing O]

theorem P2M_GlobalTheory_CompanionTheory_Ar_Cusp_EigMap_mem_eigSp_iff__7352eefe652e (ρ : O →+* Module.End k V) (σ : O →+* k) (x : V) :
    x ∈ eigSp ρ σ ↔ ∀ a, ρ a x = σ a • x := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«Cusp».«EigMap».«mem_eigSp_iff'» := P2M_GlobalTheory_CompanionTheory_Ar_Cusp_EigMap_mem_eigSp_iff__7352eefe652e
