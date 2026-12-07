-- Prove2me | Theorems.hex_3e.hex_62.Thm_GlobalTheory_CompanionTheory_GL2DualWhittakerPair_FlR_iterA
-- name    : GlobalTheory.CompanionTheory.GL2DualWhittakerPair.FlR.iterA
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:01:19.099506+00:00
-- url     : https://prove2.me/theorems/3e62662b-5ff7-5e42-88b9-2b615e61cae2
-- title:
--   Fl R: iter A
-- statement:
--   The Fl R construction uses the iter A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RightPartialFourierTwistedIntegral.lean#L108-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RightPartialFourierTwistedIntegral.lean#L108-L112

import Mathlib
import Definitions.hex_56.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Lpart
import Definitions.hex_c9.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PartialFourierInversion
import Definitions.hex_cf.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RightPartialFourierTwistedIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.GL2DualWhittakerPair
open scoped ValuativeRel Topology
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2DualWhittakerPair GlobalTheory.CompanionTheory.GL2DualWhittakerPair.FlR
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.GL2DualWhittakerPair.FlR.iterA (ψ : AddChar F Circle) (g : (Fin 2 × Fin 2 → F) → ℂ) (hg : Integrable g (mM ψ)) :
    ∫ X, g X ∂mM ψ = ∫ c, ∫ a, ∫ b, ∫ d, g (ent a b d c)
      ∂selfDualMeasure ψ ∂selfDualMeasure ψ ∂selfDualMeasure ψ ∂selfDualMeasure ψ := by sorry
