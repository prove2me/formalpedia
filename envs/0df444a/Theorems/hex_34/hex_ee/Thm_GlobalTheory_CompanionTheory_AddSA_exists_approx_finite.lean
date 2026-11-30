-- Prove2me | Theorems.hex_34.hex_ee.Thm_GlobalTheory_CompanionTheory_AddSA_exists_approx_finite
-- name    : GlobalTheory.CompanionTheory.AddSA.exists_approx_finite
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:50:16.248392+00:00
-- url     : https://prove2.me/theorems/34eeff8a-1b88-5958-9930-8c741cd8647a
-- title:
--   Add SA: exists approx finite
-- statement:
--   The Add SA construction uses the exists approx finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DenseRationalsPlusSinglePlaceAdeles.lean#L12-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DenseRationalsPlusSinglePlaceAdeles.lean#L12-L64

import Mathlib
import Definitions.hex_e2.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeakApproximationIntegral
import Definitions.hex_1a.hex_7c.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharDual
import Definitions.hex_16.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DenseRationalsPlusSinglePlaceAdeles
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Pointwise Topology
open IsDedekindDomain NumberField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AddSA
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.CompanionTheory.AddSA.exists_approx_finite (w : InfinitePlace F) (x : InfiniteAdeleRing F)
    (y : FiniteAdeleRing (𝓞 F) F) (O : ∀ v : InfinitePlace F, Set v.Completion)
    (hO : ∀ v, O v ∈ 𝓝 (x v)) {U : Set (FiniteAdeleRing (𝓞 F) F)} (hU : U ∈ 𝓝 y) :
    ∃ t : F, (∀ v, v ≠ w → algebraMap F v.Completion t ∈ O v) ∧
      algebraMap F (FiniteAdeleRing (𝓞 F) F) t ∈ U := by sorry
