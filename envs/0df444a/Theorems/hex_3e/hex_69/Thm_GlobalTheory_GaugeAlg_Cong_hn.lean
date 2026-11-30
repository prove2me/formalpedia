-- Prove2me | Theorems.hex_3e.hex_69.Thm_GlobalTheory_GaugeAlg_Cong_hn
-- name    : GlobalTheory.GaugeAlg.Cong.hn
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T00:13:41.302104+00:00
-- url     : https://prove2.me/theorems/3e69ec79-6009-51dc-b197-80aa657c4956
-- title:
--   Cong: hn
-- statement:
--   The Cong construction uses the hn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsCoboundaryOfInvariantUnitaryStepConstants.lean#L105-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsCoboundaryOfInvariantUnitaryStepConstants.lean#L105-L113

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_24.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HermitianFormFiniteZerosOnLineCmExt
import Definitions.hex_56.hex_57.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCoboundaryOfInvariantUnitaryStepConstants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GaugeAlg
open Matrix Formalism.UG
variable {E : Type} [Field E] (s : E →+* E)
variable {s}

theorem GlobalTheory.GaugeAlg.Cong.hn (hs : ∀ x, s (s x) = x) {n : ℕ} {J K : Matrix (Fin n) (Fin n) E} (h : Cong s J K)
    (hJ : HN s J) : HN s K := by sorry
