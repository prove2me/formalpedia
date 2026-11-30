-- Prove2me | Theorems.hex_2f.hex_43.Thm_UpperTheory_V_UnitaryThreeInertia_max_le_of_gen
-- name    : UpperTheory.V.UnitaryThreeInertia.max_le_of_gen
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:38:16.803185+00:00
-- url     : https://prove2.me/theorems/2f431d5d-4589-53ca-86f0-31ea7dcc0b05
-- title:
--   Unitary Three Inertia: max le of gen
-- statement:
--   The Unitary Three Inertia construction uses the max le of gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/WPresGen.lean#L121-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/WPresGen.lean#L121-L157

import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
import Definitions.hex_25.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_MvPowerSeriesEvalOfPowMem
import Definitions.hex_d8.hex_16.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_WPresGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing MvPowerSeries UpperTheory.V.Alg
open UpperTheory UpperTheory.V UpperTheory.V.UnitaryThreeInertia
variable {O R : Type} [CommRing O] [IsLocalRing O] [CommRing R] [Algebra O R] [IsCO O R]

theorem UpperTheory.V.UnitaryThreeInertia.max_le_of_gen {S : Type} (x : S → R) (hx : ∀ s, x s ∈ maximalIdeal R)
    (hgen : ∀ (R' : Type) [CommRing R'] [Algebra O R'] [IsCO O R'] (f f' : R →ₐ[O] R'),
      (∀ s, f (x s) = f' (x s)) → f = f') :
    maximalIdeal R ≤ Ideal.span (Set.range x) ⊔ (maximalIdeal O).map (algebraMap O R) ⊔ maximalIdeal R ^ 2 := by sorry
