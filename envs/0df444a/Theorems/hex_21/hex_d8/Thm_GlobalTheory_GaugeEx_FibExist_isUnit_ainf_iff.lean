-- Prove2me | Theorems.hex_21.hex_d8.Thm_GlobalTheory_GaugeEx_FibExist_isUnit_ainf_iff
-- name    : GlobalTheory.GaugeEx.FibExist.isUnit_ainf_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:54:21.292584+00:00
-- url     : https://prove2.me/theorems/21d873d7-49a5-5b61-b5cb-62287e37c1d0
-- title:
--   Fib Exist: is Unit ainf iff
-- statement:
--   The Fib Exist construction uses the is Unit ainf iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsFibreFamilyHermitianLengthInfiniteAdeles.lean#L393-L397
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsFibreFamilyHermitianLengthInfiniteAdeles.lean#L393-L397

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_7e.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousDistribHaarCharUnits
import Definitions.hex_ad.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsNiceLocalFieldProductRingInfiniteAdelesComplet
import Definitions.hex_24.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HermitianFormFiniteZerosOnLineCmExt
import Definitions.hex_18.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFibreFamilyHermitianLengthInfiniteAdeles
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
open GlobalTheory GlobalTheory.GaugeEx GlobalTheory.GaugeEx.FibExist

theorem GlobalTheory.GaugeEx.FibExist.isUnit_ainf_iff {F : Type} [Field F] [NumberField F] (c : Ainf F) :
    IsUnit c ↔ ∀ w, c w ≠ 0 := by sorry
