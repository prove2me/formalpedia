-- Prove2me | Theorems.hex_1e.hex_35.Thm_GlobalTheory_SgInf_TruncNorm_hsNormSq_eq
-- name    : GlobalTheory.SgInf.TruncNorm.hsNormSq_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:05:24.41546+00:00
-- url     : https://prove2.me/theorems/1e35b3ef-af5c-59e2-8fc8-d185cc222d64
-- title:
--   Trunc Norm: hs Norm Sq eq
-- statement:
--   The Trunc Norm construction uses the hs Norm Sq eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselFunctionalTwoSided.lean#L112-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselFunctionalTwoSided.lean#L112-L126

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_32.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselSubgroupsClosedUnitaryWCompactStatement
import Definitions.hex_74.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselSubgroupRepTwistedIsUnitaryRepStatement
import Definitions.hex_3f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnimodularBesselSubgroupsUWNStatement
import Definitions.hex_92.hex_19.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselFunctionalTwoSided
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.SgInf GlobalTheory.SgInf.TruncNorm
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {Wp : Type*} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
variable {Wq : Type*} [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq]

theorem GlobalTheory.SgInf.TruncNorm.hsNormSq_eq [FiniteDimensional ℂ Wq] {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ Wp)
    (A : Wq →L[ℂ] Wp) :
    ((hsNormSq A : ℝ) : ℂ) = ∑ j, ∑ i, ⟪e i, A (stdOrthonormalBasis ℂ Wq j)⟫_ℂ *
      star ⟪e i, A (stdOrthonormalBasis ℂ Wq j)⟫_ℂ := by sorry
