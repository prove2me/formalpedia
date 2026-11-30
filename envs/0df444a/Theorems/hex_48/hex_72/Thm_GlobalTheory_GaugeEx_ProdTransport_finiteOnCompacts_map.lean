-- Prove2me | Theorems.hex_48.hex_72.Thm_GlobalTheory_GaugeEx_ProdTransport_finiteOnCompacts_map
-- name    : GlobalTheory.GaugeEx.ProdTransport.finiteOnCompacts_map
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:13:48.05727+00:00
-- url     : https://prove2.me/theorems/48721d4f-fe92-5417-8e24-cc6133399186
-- title:
--   Prod Transport: finite On Compacts map
-- statement:
--   The Prod Transport construction uses the finite On Compacts map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsRestrictedProductTupleMeasureMapLeftRightActio.lean#L175-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsRestrictedProductTupleMeasureMapLeftRightActio.lean#L175-L181

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_8d.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasurableEmbeddingAdelicTupleLocalComponentsStatement
import Definitions.hex_18.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralPointsFinitePlaceTensorPropertiesStatement
import Definitions.hex_c1.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsRestrictedProductTupleMeasureMapLeftRightActio
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.GaugeEx GlobalTheory.GaugeEx.ProdTransport
variable {S : Type} [CommRing S] {n M : ℕ}

theorem GlobalTheory.GaugeEx.ProdTransport.finiteOnCompacts_map {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (e : Y ≃ₜ Y) (m : Measure Y) (hm : IsFiniteMeasureOnCompacts m) :
    IsFiniteMeasureOnCompacts (m.map e) := by sorry
