-- Prove2me | Theorems.hex_28.hex_56.Thm_GlobalTheory_CompanionTheory_MajHeight_infPart_le
-- name    : GlobalTheory.CompanionTheory.MajHeight.infPart_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:03:23.01805+00:00
-- url     : https://prove2.me/theorems/28565e30-0eea-5615-ae28-62618e156be7
-- title:
--   Maj Height: inf Part le
-- statement:
--   The Maj Height construction uses the inf Part le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AdelicNormRatVectorBound.lean#L23-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AdelicNormRatVectorBound.lean#L23-L33

import Mathlib
import Definitions.hex_29.hex_53.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_AdelicGaussians_UpperRightUnipotentInvariance
import Definitions.hex_ba.hex_80.Def_GroundTheory_AutomorphicForms_ReductionFinite
import Definitions.hex_68.hex_ce.Def_GroundTheory_AutomorphicForms_ReductionMahler
import Definitions.hex_75.hex_0d.Def_GroundTheory_AutomorphicForms_ReductionSiegel
import Definitions.hex_f9.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicNormRatVectorBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.GA
open scoped NumberField.AdeleRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MajHeight

theorem GlobalTheory.CompanionTheory.MajHeight.infPart_le (y : Fin 3 → ℚ) :
    ∏ w : InfinitePlace ℚ, Reduction.euclidNorm (Reduction.infComp w (Reduction.ratVec y)) ^ w.mult
      ≤ ∑ i, |((y i : ℚ) : ℝ)| := by sorry
