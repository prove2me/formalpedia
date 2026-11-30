-- Prove2me | Theorems.hex_2c.hex_5d.Thm_GlobalTheory_GaugeEx_ModDet_modu_mul
-- name    : GlobalTheory.GaugeEx.ModDet.modu_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:29:24.952992+00:00
-- url     : https://prove2.me/theorems/2c5dc18d-a78e-4259-86b9-6d61966abb19
-- title:
--   Mod Det: modu mul
-- statement:
--   The Mod Det construction uses the modu mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/VectorTupleProductMeasureTwoSidedAction.lean#L89-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/VectorTupleProductMeasureTwoSidedAction.lean#L89-L92

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_5e.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_VectorTupleProductMeasureTwoSidedAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx Matrix
open scoped TensorProduct NNReal ENNReal Pointwise Kronecker
open GlobalTheory GlobalTheory.GaugeEx GlobalTheory.GaugeEx.ModDet
variable {S : Type} [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] [LocallyCompactSpace S]

theorem GlobalTheory.GaugeEx.ModDet.modu_mul {a b : S} (ha : IsUnit a) (hb : IsUnit b) : modu S (a * b) = modu S a * modu S b := by sorry
