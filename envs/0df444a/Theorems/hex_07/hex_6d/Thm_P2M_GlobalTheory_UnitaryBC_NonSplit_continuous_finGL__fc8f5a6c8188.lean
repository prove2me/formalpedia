-- Prove2me | Theorems.hex_07.hex_6d.Thm_P2M_GlobalTheory_UnitaryBC_NonSplit_continuous_finGL__fc8f5a6c8188
-- name    : P2M_GlobalTheory_UnitaryBC_NonSplit_continuous_finGL__fc8f5a6c8188
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:23:01.932123+00:00
-- url     : https://prove2.me/theorems/076da381-8705-54cf-9cc0-0a3fef8d2981
-- title:
--   P2 M Global Theory Unitary BC Non Split continuous fin GL  fc8f5a6c8188: P2 M Global Theory Unitary BC Non Split continuous fin GL  fc8f5a6c8188
-- statement:
--   The P2 M Global Theory Unitary BC Non Split continuous fin GL  fc8f5a6c8188 construction uses the P2 M Global Theory Unitary BC Non Split continuous fin GL  fc8f5a6c8188 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsLocalUnitaryEmbeddingDefiniteUnitaryNonspl.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsLocalUnitaryEmbeddingDefiniteUnitaryNonspl.lean#L21-L23

import Mathlib
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_b1.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSatAtConstOne
import Definitions.hex_36.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyEquivLocProdTriv
import Definitions.hex_b7.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EquivOfISupRange
import Definitions.hex_18.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLocCompAndIsLocLoc
import Definitions.hex_fe.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLocalUnitaryEmbeddingDefiniteUnitaryNonspl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC Formalism.UG
open GlobalTheory GlobalTheory.UnitaryBC GlobalTheory.UnitaryBC.NonSplit
variable {E : Type} [Field E] [NumberField E]

theorem P2M_GlobalTheory_UnitaryBC_NonSplit_continuous_finGL__fc8f5a6c8188 (n : ℕ) : Continuous (finGL E n) := by sorry

alias «GlobalTheory».«UnitaryBC».«NonSplit».«continuous_finGL'» := P2M_GlobalTheory_UnitaryBC_NonSplit_continuous_finGL__fc8f5a6c8188
