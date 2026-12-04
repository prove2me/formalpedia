-- Prove2me | Theorems.hex_0c.hex_85.Thm_GroundTheory_PAdicHodge_PhiModule_isEquivariant_subquotMap
-- name    : GroundTheory.PAdicHodge.PhiModule.isEquivariant_subquotMap
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:59:43.316503+00:00
-- url     : https://prove2.me/theorems/0c8514b1-edc4-58c0-a9df-94aa90548975
-- title:
--   Phi Module: is Equivariant subquot Map
-- statement:
--   The Phi Module construction uses the is Equivariant subquot Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeRobbaPure.lean#L276-L282
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeRobbaPure.lean#L276-L282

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

theorem GroundTheory.PAdicHodge.PhiModule.isEquivariant_subquotMap {Φ : M →ₛₗ[F.phi] M} {P X Z Y : Submodule (Robba K) M}
    (hP : IsStable Φ P) (hX : IsStable Φ X) (hZ : IsStable Φ Z) (hY : IsStable Φ Y)
    (hXY : X ≤ Y) (hPZ : P ≤ Z) :
    IsEquivariant (subquotMap hXY hPZ) (subquot Φ P X hP hX) (subquot Φ Z Y hZ hY) := by sorry
