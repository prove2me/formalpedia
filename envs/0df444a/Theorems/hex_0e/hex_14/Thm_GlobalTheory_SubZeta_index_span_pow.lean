-- Prove2me | Theorems.hex_0e.hex_14.Thm_GlobalTheory_SubZeta_index_span_pow
-- name    : GlobalTheory.SubZeta.index_span_pow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:04:16.593256+00:00
-- url     : https://prove2.me/theorems/0e14c1b9-21de-4501-a39f-701afc8f5965
-- title:
--   Sub Zeta: index span pow
-- statement:
--   The Sub Zeta construction uses the index span pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SumSublatticeIndexRpowLeSolomon.lean#L19-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SumSublatticeIndexRpowLeSolomon.lean#L19-L43

import Mathlib
import Definitions.hex_8d.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumSublatticeIndexRpowLeSolomon
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped InnerProductSpace BigOperators
open GlobalTheory GlobalTheory.SubZeta
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem GlobalTheory.SubZeta.index_span_pow {ϖ : O} (hϖ : Irreducible ϖ) (n : ℕ) :
    (Ideal.span {ϖ ^ n} : Ideal O).toAddSubgroup.index =
      Nat.card (IsLocalRing.ResidueField O) ^ n := by sorry
