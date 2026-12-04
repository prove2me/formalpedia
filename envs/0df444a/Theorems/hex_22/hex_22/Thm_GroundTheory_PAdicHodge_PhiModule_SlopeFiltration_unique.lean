-- Prove2me | Theorems.hex_22.hex_22.Thm_GroundTheory_PAdicHodge_PhiModule_SlopeFiltration_unique
-- name    : GroundTheory.PAdicHodge.PhiModule.SlopeFiltration.unique
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:05:48.334053+00:00
-- url     : https://prove2.me/theorems/2222fa39-947d-56a3-a37b-7b4fbcba1c05
-- title:
--   Slope Filtration: unique
-- statement:
--   The Slope Filtration construction uses the unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeRobbaPure.lean#L406-L447
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeRobbaPure.lean#L406-L447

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

theorem GroundTheory.PAdicHodge.PhiModule.SlopeFiltration.unique (S₁ S₂ : SlopeFiltration F Φ) :
    S₁.length = S₂.length ∧ S₁.N = S₂.N ∧ ∀ i < S₁.length, S₁.slope i = S₂.slope i := by sorry
