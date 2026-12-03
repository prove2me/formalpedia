-- Prove2me | solution 2 for GlobalTheory.GaussInner.pr_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T05:28:36.773154+00:00
-- url     : https://prove2.me/submissions/f0f52dd0-5dd3-4c48-98f9-f511ed3020b0

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_81.hex_33.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_OscActMonomialOfUnique
import Definitions.hex_c4.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GaussianVectorAnnihilatorEquations
import Definitions.hex_d3.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsUnitDetOneSubConjTransposeMulContractions
import Definitions.hex_f2.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoeffXMulOfNotMem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MvPowerSeries GlobalTheory.FockSeq
open GlobalTheory GlobalTheory.GaussInner
variable {σ : Type} [DecidableEq σ]
variable {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
omit [DecidableEq σ]
namespace GlobalTheory.GaussInner
theorem _root_.solution (E E' : dil σ) : pr ht E E' = ∑' α, term t E.1 E'.1 α := rfl
end GlobalTheory.GaussInner
