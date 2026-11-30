-- Prove2me | Theorems.hex_1a.hex_f2.Thm_GlobalTheory_SlopeGalois_eq_sum_trace
-- name    : GlobalTheory.SlopeGalois.eq_sum_trace
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:01:27.247146+00:00
-- url     : https://prove2.me/theorems/1af20189-499a-533b-b23c-d5480ba682bd
-- title:
--   Slope Galois: eq sum trace
-- statement:
--   The Slope Galois construction uses the eq sum trace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SlopeSqSubLeOfGaloisStable.lean#L51-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SlopeSqSubLeOfGaloisStable.lean#L51-L66

import Mathlib
import Definitions.hex_7d.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsProbabilityMeasureMuPart
import Definitions.hex_cd.hex_b0.Def_Formalism_MeanHeightDescent_DivisionInequalityWithCovolume
import Definitions.hex_e8.hex_c3.Def_Formalism_MeanHeightDescent_CovolumeFullAssemblyWeighted
import Definitions.hex_d0.hex_be.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_DualPl
import Definitions.hex_0a.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SlopeSqSubLeSlopeSqSpan
import Definitions.hex_ea.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SlopeSqSubLeOfGaloisStable
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.AllWt Module TensorProduct Matrix GlobalTheory.SlopeExt
open scoped nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.SlopeGalois

theorem GlobalTheory.SlopeGalois.eq_sum_trace {K K' ι : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K']
    [IsGalois K K'] [Fintype ι] [DecidableEq ι] (b : Basis ι ℚ K') (y : K') :
    ∑ r, algebraMap K K' (Algebra.trace K K'
      ((Algebra.traceForm ℚ K').dualBasis (traceForm_nondegenerate ℚ K') b r * y)) * b r = y := by sorry
