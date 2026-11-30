-- Prove2me | Theorems.hex_02.hex_57.Thm_Formalism_MainNotions_G_GLWeightTheory_equivariant_injective_of_cyclic
-- name    : Formalism.MainNotions.G.GLWeightTheory.equivariant_injective_of_cyclic
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:36:30.188959+00:00
-- url     : https://prove2.me/theorems/0257865e-92a8-5a2c-8f5c-da70274851c5
-- title:
--   GLWeight Theory: equivariant injective of cyclic
-- statement:
--   The GLWeight Theory construction uses the equivariant injective of cyclic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/EquivariantInjectiveOfCyclic.lean#L99-L277
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/EquivariantInjectiveOfCyclic.lean#L99-L277

import Definitions.hex_25.hex_0d.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_EquivariantKillsCyclicOfZero
import Definitions.hex_d8.hex_f8.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_EquivariantInjectiveOfCyclic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees

theorem Formalism.MainNotions.G.GLWeightTheory.equivariant_injective_of_cyclic (D : Formalism.BasicNotions.D7) (h2 : adm2 D) {n : ℕ} {K G V : Type} [Field K] [CharZero K]
    [AddCommGroup G] [Module K G] [FiniteDimensional K G] [AddCommGroup V] [Module K V]
    (EG : GLOps n K G) (hEG : IsGLRep EG) (E : GLOps n K V) (lam : Fin n → ℤ) (g0 : G) (hg0 : IsHWV EG lam g0)
    (hcyc : cyclicSubmodule EG g0 = ⊤) (F : G →ₗ[K] V) (hF : IsEquivariantMap EG E F) (hne : F g0 ≠ 0) :
    LinearMap.ker F = ⊥ := by sorry
