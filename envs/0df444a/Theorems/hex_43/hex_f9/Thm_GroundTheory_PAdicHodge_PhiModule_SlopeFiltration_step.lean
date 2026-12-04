-- Prove2me | Theorems.hex_43.hex_f9.Thm_GroundTheory_PAdicHodge_PhiModule_SlopeFiltration_step
-- name    : GroundTheory.PAdicHodge.PhiModule.SlopeFiltration.step
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:59:43.303144+00:00
-- url     : https://prove2.me/theorems/43f9b519-9824-5d40-935f-867d3e42b37c
-- title:
--   Slope Filtration: step
-- statement:
--   The Slope Filtration construction uses the step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeRobbaPure.lean#L353-L404
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeRobbaPure.lean#L353-L404

import Mathlib
import Definitions.hex_df.hex_62.Def_GroundTheory_PAdicHodge_SlopeRobbaDegree
import Definitions.hex_4f.hex_63.Def_GroundTheory_PAdicHodge_SlopeRobbaPure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Module Matrix
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsDiscreteValuationRing (normInteger K)]
open GroundTheory.PAdicHodge.PhiModule
variable {F : FrobeniusLift K}
variable {A B : Type*} [AddCommGroup A] [Module (Robba K) A] [Module.Free (Robba K) A]
  [Module.Finite (Robba K) A] [AddCommGroup B] [Module (Robba K) B] [Module.Free (Robba K) B]
  [Module.Finite (Robba K) B]
variable {M : Type*} [AddCommGroup M] [Module (Robba K) M] [Module.Free (Robba K) M]
  [Module.Finite (Robba K) M]
open GroundTheory.PAdicHodge.PhiModule.SlopeFiltration
variable {Φ : M →ₛₗ[F.phi] M}

theorem GroundTheory.PAdicHodge.PhiModule.SlopeFiltration.step (S₁ S₂ : SlopeFiltration F Φ) {i : ℕ} (hi₁ : i < S₁.length) (hi₂ : i < S₂.length)
    (hN : S₁.N i = S₂.N i) (hs : S₁.slope i ≤ S₂.slope i) :
    S₁.N (i + 1) ≤ S₂.N (i + 1) ∧ S₂.slope i ≤ S₁.slope i := by sorry
