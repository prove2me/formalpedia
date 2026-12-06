-- Prove2me | Theorems.hex_28.hex_06.Thm_GlobalTheory_HolDict_inner_eigen_of_norm
-- name    : GlobalTheory.HolDict.inner_eigen_of_norm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T20:16:49.513774+00:00
-- url     : https://prove2.me/theorems/2806dc30-6d5f-5e37-994f-bd3505ae4435
-- title:
--   Hol Dict: inner eigen of norm
-- statement:
--   The Hol Dict construction uses the inner eigen of norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicDiscreteSeriesModelsUnitarilyEquivale.lean#L121-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicDiscreteSeriesModelsUnitarilyEquivale.lean#L121-L129

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_de.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsometricIntertwinerOfMatrixCoeffEq
import Definitions.hex_df.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtremalVectorMatrixCoeffHolomorphicTypeStatement
import Definitions.hex_6c.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiscreteSeriesModelUnitaryIrreducibleOrthonormalStatement
import Definitions.hex_ac.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicTypeEqZeroOfTorusLawAtOneStatement
import Definitions.hex_28.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicDiscreteSeriesModelsUnitarilyEquivale
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.HolDict

theorem GlobalTheory.HolDict.inner_eigen_of_norm {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (A : H →L[ℂ] H)
    (hA : ∀ y, ‖A y‖ = ‖y‖) {v : H} (hv : ‖v‖ = 1) {c : ℂ} (hc : A v = c • v) (y : H) : ⟪v, A y⟫_ℂ = c * ⟪v, y⟫_ℂ := by sorry
