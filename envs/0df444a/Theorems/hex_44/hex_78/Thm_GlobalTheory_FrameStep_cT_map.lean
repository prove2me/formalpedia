-- Prove2me | Theorems.hex_44.hex_78.Thm_GlobalTheory_FrameStep_cT_map
-- name    : GlobalTheory.FrameStep.cT_map
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:20:28.764148+00:00
-- url     : https://prove2.me/theorems/4478f9ef-b8f4-51a8-ac1d-23d80ec1e576
-- title:
--   Frame Step: c T map
-- statement:
--   The Frame Step construction uses the c T map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnitaryStabilizerAnisotropicVectorEquivComplemen.lean#L189-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnitaryStabilizerAnisotropicVectorEquivComplemen.lean#L189-L192

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_ad.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryStabilizerAnisotropicVectorEquivComplemen
import Theorems.hex_11.hex_ac.Thm_Formalism_UG_P_cT_map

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
open GlobalTheory GlobalTheory.FrameStep
open Formalism.UG (cT cT_mul cT_one UJ)
variable {F E : Type} [Field F] [Field E] [Algebra F E] (σ : E →ₐ[F] E)

theorem GlobalTheory.FrameStep.cT_map (R : Type) [CommRing R] [Algebra F R] {p q : Type} (U : Matrix p q E) :
    cT (sigR R σ) (U.map (inclR R)) = (cT (σ : E →+* E) U).map (inclR (F := F) R) := by sorry
