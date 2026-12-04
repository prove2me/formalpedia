-- Prove2me | Theorems.hex_2a.hex_44.Thm_GroundTheory_PAdicHodge_PhiModule_IsPure_hom_eq_zero
-- name    : GroundTheory.PAdicHodge.PhiModule.IsPure.hom_eq_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:00:00.815613+00:00
-- url     : https://prove2.me/theorems/2a44d4ee-052f-5296-99f9-49b848abffaa
-- title:
--   Is Pure: hom eq zero
-- statement:
--   The Is Pure construction uses the hom eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeRobbaPure.lean#L205-L261
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeRobbaPure.lean#L205-L261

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

theorem GroundTheory.PAdicHodge.PhiModule.IsPure.hom_eq_zero {ΦA : A →ₛₗ[F.phi] A} {ΦB : B →ₛₗ[F.phi] B} {s t : ℚ}
    (hA : IsPure F ΦA s) (hB : IsPure F ΦB t) (hst : s < t) {f : A →ₗ[Robba K] B}
    (hf : IsEquivariant f ΦA ΦB) : f = 0 := by sorry
