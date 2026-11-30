-- Prove2me | Theorems.hex_48.hex_79.Thm_P2M_GlobalTheory_T_stabilizer_relIndex_intUnits_ne_zero__1ac2059bb534
-- name    : P2M_GlobalTheory_T_stabilizer_relIndex_intUnits_ne_zero__1ac2059bb534
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:14:22.455135+00:00
-- url     : https://prove2.me/theorems/487972ed-f8a9-5467-ab1a-43ac5a5ad01e
-- title:
--   P2 M Global Theory T stabilizer rel Index int Units ne zero  1ac2059bb534: P2 M Global Theory T stabilizer rel Index int Units ne zero  1ac2059bb534
-- statement:
--   The P2 M Global Theory T stabilizer rel Index int Units ne zero  1ac2059bb534 construction uses the P2 M Global Theory T stabilizer rel Index int Units ne zero  1ac2059bb534 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/StabilizerRelIndexIntUnitsNeZeroStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/StabilizerRelIndexIntUnitsNeZeroStatement.lean#L6-L7

import Mathlib
import Definitions.hex_2e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StabilizerRelIndexIntUnitsNeZero
import Definitions.hex_c2.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ComapInlMemStLat
import Definitions.hex_7f.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StabilizerRelIndexIntUnitsNeZeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.UnitLemma Polynomial
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_stabilizer_relIndex_intUnits_ne_zero__1ac2059bb534 : ∀ (O E A : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Finite (IsLocalRing.ResidueField O)] [Field E] [Algebra O E] [IsFractionRing O E] [CommRing A] [Algebra O A] [Algebra E A] [IsScalarTower O E A] [Module.Finite E A] (g : A), (LinearMap.mulLeft E g).charpoly.Separable → ∀ L : stLat O E g, (MulAction.stabilizer Aˣ L).relIndex (intUnits O A) ≠ 0 := by sorry

alias «GlobalTheory».«T».«stabilizer_relIndex_intUnits_ne_zero'» := P2M_GlobalTheory_T_stabilizer_relIndex_intUnits_ne_zero__1ac2059bb534
