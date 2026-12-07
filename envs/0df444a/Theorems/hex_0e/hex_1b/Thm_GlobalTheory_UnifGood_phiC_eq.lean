-- Prove2me | Theorems.hex_0e.hex_1b.Thm_GlobalTheory_UnifGood_phiC_eq
-- name    : GlobalTheory.UnifGood.phiC_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:03:59.434543+00:00
-- url     : https://prove2.me/theorems/0e1ba372-4e57-577f-a895-533d839a1cd0
-- title:
--   Unif Good: phi C eq
-- statement:
--   The Unif Good construction uses the phi C eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniformisationGoodEmbeddingIndependentReadings.lean#L30-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniformisationGoodEmbeddingIndependentReadings.lean#L30-L36

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_80.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormAdelicFunctionsEqModelValuesSemilinearStatement
import Definitions.hex_e8.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicCuspSectionsEqSpanReadingsStatement
import Definitions.hex_f1.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormAdelicFunctionsIndependentGoodEmbeddingStatement
import Definitions.hex_0a.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertModelExtremalValuesEqHolomorphicCuspFormsStatement
import Definitions.hex_a6.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IpMSelfEqZero
import Definitions.hex_a8.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationGoodEmbeddingIndependentReadings
import Theorems.hex_cf.hex_23.Thm_GlobalTheory_CuspFormValues_phiC_eq
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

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
open GlobalTheory GlobalTheory.UnifGood

theorem GlobalTheory.UnifGood.phiC_eq {D : D7} (T : CoreJ D) {j : ℕ} {σ : T.Q.c.F →+* ℂ} {W : HSp D} (hV : T.V j σ = W)
    (a : (D.host.E →+* ℂ) × ℕ → ℕ) (f : T.R j) :
    phiC T hV a f = ((lieFac (T.Q.Dw j) (xiR D) a : ℝ) : ℂ) •
      adel W (castDict hV (T.dict j σ)) (muPin W (castDict hV (T.dict j σ)) (castDict hV (T.mu j σ)) (T.cE j σ))
        (rdU (T.U j σ) f) := by sorry
