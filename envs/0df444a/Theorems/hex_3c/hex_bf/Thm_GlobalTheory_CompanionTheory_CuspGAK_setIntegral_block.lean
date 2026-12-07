-- Prove2me | Theorems.hex_3c.hex_bf.Thm_GlobalTheory_CompanionTheory_CuspGAK_setIntegral_block
-- name    : GlobalTheory.CompanionTheory.CuspGAK.setIntegral_block
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:59:53.200465+00:00
-- url     : https://prove2.me/theorems/3cbf9064-fa8b-55fd-b1fb-d3c13e86a1da
-- title:
--   Cusp GAK: set Integral block
-- statement:
--   The Cusp GAK construction uses the set Integral block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondPositionBijective.lean#L45-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondPositionBijective.lean#L45-L63

import Mathlib
import Definitions.hex_16.hex_37.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_AdFormOf
import Definitions.hex_26.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondPositionBijective
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3
open GroundTheory.Automorphic.FourierWhittaker (vecDomain vecMeasure)
open scoped NumberField.AdeleRing
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CuspGAK
variable (K : Type) [Field K] [NumberField K]

theorem GlobalTheory.CompanionTheory.CuspGAK.setIntegral_block {r : ℕ} (e : Fin 2 ≃ UPos 3 r) (F : (UPos 3 r → 𝔸[K]) → ℂ) :
    ∫ X in unipFundamentalDomain K 3 r, F X ∂unipMeasure K 3 r =
      ∫ y in vecDomain K (Fin 2), F (fun p => y (e.symm p)) ∂vecMeasure K (Fin 2) := by sorry
