-- Prove2me | Theorems.hex_48.hex_98.Thm_GroundTheory_PAdicHodge_PhiModule_SlopeFiltration_lt_length_of_ne_top
-- name    : GroundTheory.PAdicHodge.PhiModule.SlopeFiltration.lt_length_of_ne_top
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:59:59.978602+00:00
-- url     : https://prove2.me/theorems/489898e8-e4ed-59f8-a79a-697acf84e2bd
-- title:
--   Slope Filtration: lt length of ne top
-- statement:
--   The Slope Filtration construction uses the lt length of ne top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeRobbaPure.lean#L349-L351
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeRobbaPure.lean#L349-L351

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

theorem GroundTheory.PAdicHodge.PhiModule.SlopeFiltration.lt_length_of_ne_top (S : SlopeFiltration F Φ) {i : ℕ} (h : S.N i ≠ ⊤) : i < S.length := by sorry
