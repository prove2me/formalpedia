-- Prove2me | Theorems.hex_03.hex_c6.Thm_GlobalTheory_PowerImageOpen_bounded
-- name    : GlobalTheory.PowerImageOpen.bounded
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T17:42:35.942413+00:00
-- url     : https://prove2.me/theorems/03c66fb8-73b8-52ea-b22c-0fc0f8e05969
-- title:
--   Power Image Open: bounded
-- statement:
--   The Power Image Open construction uses the bounded property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IntegralOfBounded.lean#L129-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IntegralOfBounded.lean#L129-L206

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_91.hex_c3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_FiniteAlgebraLocalCompletion
import Definitions.hex_a2.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralOfBounded
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Topology Filter
open GlobalTheory GlobalTheory.PowerImageOpen
variable {l : ℕ} [Fact l.Prime] {LL : Type} [Field LL] [Algebra ℚ_[l] LL] [TopologicalSpace LL]
  {O : Type} [CommRing O] [Algebra O LL]

theorem GlobalTheory.PowerImageOpen.bounded [IsDomain O] [IsDiscreteValuationRing O] [IsModuleTopology ℚ_[l] LL]
    [IsTopologicalRing LL] (hinj : Function.Injective (algebraMap O LL))
    (ho : IsOpen (Set.range (algebraMap O LL)))
    {d : ℕ} (e : LL ≃ₗ[ℚ_[l]] (Fin d → ℚ_[l])) (he : Continuous e) (he' : Continuous e.symm) :
    ∃ n : ℕ, ∀ x ∈ Set.range (algebraMap O LL), ‖(l : ℚ_[l])‖ ^ n * ‖e x‖ ≤ 1 := by sorry
