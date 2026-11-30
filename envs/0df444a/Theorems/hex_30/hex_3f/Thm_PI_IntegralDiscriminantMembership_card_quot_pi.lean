-- Prove2me | Theorems.hex_30.hex_3f.Thm_PI_IntegralDiscriminantMembership_card_quot_pi
-- name    : PI.IntegralDiscriminantMembership.card_quot_pi
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:43:02.653004+00:00
-- url     : https://prove2.me/theorems/303fd998-2f90-53b5-a6a1-a6c93baf94d5
-- title:
--   Integral Discriminant Membership: card quot pi
-- statement:
--   The Integral Discriminant Membership construction uses the card quot pi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IntegralityUnderRingMap/MemIntegerOfIsIntegralMap.lean#L294-L364
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IntegralityUnderRingMap/MemIntegerOfIsIntegralMap.lean#L294-L364

import Mathlib
import Definitions.hex_53.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGDict
import Definitions.hex_0e.hex_64.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityUnderRingMap_MemIntegerOfIsIntegralMap
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel
open PI PI.IntegralDiscriminantMembership
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG

theorem PI.IntegralDiscriminantMembership.card_quot_pi {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E] (M : Model F E) (hOK : M.OK) (π : 𝒪[F]) (hπ : Irreducible π) :
    Nat.card (M.L.O ⧸ Ideal.span {(⟨algebraMap F E (π : F), (alg_mem_O M).mpr π.2⟩ : M.L.O)}) = qF F ^ 2 := by sorry
