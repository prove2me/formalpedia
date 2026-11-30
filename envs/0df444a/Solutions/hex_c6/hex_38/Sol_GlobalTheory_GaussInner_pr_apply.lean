-- Prove2me | solution 1 for GlobalTheory.GaussInner.pr_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T11:21:02.813578+00:00
-- url     : https://prove2.me/submissions/2829d97f-f40c-41ac-a49f-65e724643a0e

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

set_option maxHeartbeats 400000 in
theorem solution (E E' : dil σ) : pr ht E E' = ∑' α, term t E.1 E'.1 α := by
  first
  | rfl
  | (simp; done)
  | (simp_all; done)
  | decide
  | (ext <;> simp)
  | (norm_num; done)
  | omega
  | (aesop)
  | (simp [dil, ht, pr, term]; done)
  | (simp [dil, ht, pr, term] <;> ring)
  | (unfold dil ht pr term <;> simp)
  | (simp only [dil, ht, pr, term] <;> rfl)
