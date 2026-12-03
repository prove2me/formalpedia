-- Prove2me | Theorems.hex_30.hex_94.Thm_GlobalTheory_GoodEtale_hart_of_local
-- name    : GlobalTheory.GoodEtale.hart_of_local
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T01:15:05.6109+00:00
-- url     : https://prove2.me/theorems/30945d3d-9962-55a7-b9a8-64ff741b59ef
-- title:
--   Good Etale: hart of local
-- statement:
--   The Good Etale construction uses the hart of local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteEtaleOfGaloisDescentHartogs.lean#L41-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteEtaleOfGaloisDescentHartogs.lean#L41-L72

import Mathlib
import Definitions.hex_31.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionFreeOver
import Definitions.hex_d5.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HartTensorOfFlatStatement
import Definitions.hex_ca.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GalMapGalElt
import Definitions.hex_02.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteOfGaloisTraceRelationStatement
import Definitions.hex_ed.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisComparisonMapInjectiveOfFlatStatement
import Definitions.hex_41.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisElementDvdOfFormallyUnramifiedStatement
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalizationAtPrimeTensorOfLowHeightStatement
import Definitions.hex_a5.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmulDvdOfLocalizationAtPrimeTensorStatement
import Definitions.hex_11.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteEtaleOfGaloisDescentHartogs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.GoodEtale

theorem GlobalTheory.GoodEtale.hart_of_local : ∀ (A O M : Type) [CommRing A] [CommRing O] [Algebra A O] [AddCommGroup M] [Module O M],
    GlobalTheory.GoodEtale.Hart A O M → ∀ (a : A), a ≠ 0 → ∀ m : M,
    (∀ Q : Ideal O, Q.IsPrime → (Q.comap (algebraMap A O)).height ≤ 1 →
      ∃ s ∉ Q, ∃ m' : M, s • m = algebraMap A O a • m') →
    ∃ m' : M, m = algebraMap A O a • m' := by sorry
