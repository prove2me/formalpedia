-- Prove2me | Theorems.hex_0a.hex_4f.Thm_GlobalTheory_CompanionTheory_Ar_HT_LatTest_eigSub_le_eigQuot
-- name    : GlobalTheory.CompanionTheory.Ar.HT.LatTest.eigSub_le_eigQuot
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T00:59:59.42834+00:00
-- url     : https://prove2.me/theorems/0a4f0529-7bc7-52ca-a453-75e03ff3f6a9
-- title:
--   Lat Test: eig Sub le eig Quot
-- statement:
--   The Lat Test construction uses the eig Sub le eig Quot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/CommutativeAlgebra/EigProjRegNeZero.lean#L196-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/CommutativeAlgebra/EigProjRegNeZero.lean#L196-L198

import Mathlib
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_1e.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsDiffGenerator
import Definitions.hex_79.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_EigSubEqDifferentSmulEigQuot
import Definitions.hex_ac.hex_71.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_EigProjRegNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT GlobalTheory.CompanionTheory.Ar.HT.LatTest
open Module NumberField TensorProduct
variable {A : Type} [CommRing A] {K : Type} [Field K] [Algebra A K]
  {V : Type} [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower A K V]
  {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.CompanionTheory.Ar.HT.LatTest.eigSub_le_eigQuot (ρ : 𝓞 E →+* Module.End K V) (σ : E →+* K) (X : Submodule A V) :
    eigSub ρ σ X ≤ eigQuot ρ σ X ∧ eigQuot ρ σ X ≤ (eigSp ρ σ).restrictScalars A := by sorry
