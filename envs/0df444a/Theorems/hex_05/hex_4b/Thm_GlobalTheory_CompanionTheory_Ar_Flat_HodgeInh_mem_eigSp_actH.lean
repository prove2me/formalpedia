-- Prove2me | Theorems.hex_05.hex_4b.Thm_GlobalTheory_CompanionTheory_Ar_Flat_HodgeInh_mem_eigSp_actH
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.HodgeInh.mem_eigSp_actH
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:28:12.789641+00:00
-- url     : https://prove2.me/theorems/054b62a3-246b-50d3-91cc-ce351c75ed8f
-- title:
--   Hodge Inh: mem eig Sp act H
-- statement:
--   The Hodge Inh construction uses the mem eig Sp act H property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/LinearIndependentEigProj.lean#L410-L419
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/LinearIndependentEigProj.lean#L410-L419

import Mathlib
import Definitions.hex_47.hex_6f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenericCentreSpecializes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_e8.hex_74.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LinearIndependentEigProj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar NumberField
open GlobalTheory.CompanionTheory.Ar.Flat.HodgeInh
open HodgeDeterminantLattice
variable {Ω : Type} [Field Ω] {E : Type} [Field E] [NumberField E]
variable (σ : E →+* Ω) (bar : 𝓞 E ≃+* 𝓞 E) (ω : 𝓞 E)

theorem GlobalTheory.CompanionTheory.Ar.Flat.HodgeInh.mem_eigSp_actH (hω : ω - bar ω ≠ 0) (y : Ω × Module.Dual Ω Ω) :
    y ∈ HT.eigSp (actH σ bar) σ ↔ y.2 = 0 := by sorry
