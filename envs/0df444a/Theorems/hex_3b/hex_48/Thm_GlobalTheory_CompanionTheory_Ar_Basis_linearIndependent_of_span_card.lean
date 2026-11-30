-- Prove2me | Theorems.hex_3b.hex_48.Thm_GlobalTheory_CompanionTheory_Ar_Basis_linearIndependent_of_span_card
-- name    : GlobalTheory.CompanionTheory.Ar.Basis.linearIndependent_of_span_card
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:31:17.396529+00:00
-- url     : https://prove2.me/theorems/3b489302-58bb-5ff2-bde9-8a8af4f1128f
-- title:
--   Basis: linear Independent of span card
-- statement:
--   The Basis construction uses the linear Independent of span card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PrincipalExtensionProjectiveModule.lean#L205-L226
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PrincipalExtensionProjectiveModule.lean#L205-L226

import Mathlib
import Definitions.hex_b4.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_IdealNormPrincipalInExtension
import Definitions.hex_d3.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrincipalExtensionProjectiveModule
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Basis

theorem GlobalTheory.CompanionTheory.Ar.Basis.linearIndependent_of_span_card {R M ι : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Fintype ι] (e : ι → M)
    (hs : Submodule.span R (Set.range e) = ⊤) (hc : Fintype.card ι = Module.finrank R M) :
    LinearIndependent R e := by sorry
