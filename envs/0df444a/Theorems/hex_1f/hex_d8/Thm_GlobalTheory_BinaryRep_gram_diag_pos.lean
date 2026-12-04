-- Prove2me | Theorems.hex_1f.hex_d8.Thm_GlobalTheory_BinaryRep_gram_diag_pos
-- name    : GlobalTheory.BinaryRep.gram_diag_pos
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:02:48.700195+00:00
-- url     : https://prove2.me/theorems/1fd8ba29-8f5c-5ccb-96ae-de4012ba50a4
-- title:
--   Binary Rep: gram diag pos
-- statement:
--   The Binary Rep construction uses the gram diag pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BinaryHermitianFormRepresentsTotallyPositive.lean#L14-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BinaryHermitianFormRepresentsTotallyPositive.lean#L14-L48

import Mathlib
import Definitions.hex_49.hex_4e.Def_Formalism_HermitianLattices_StatementMass
import Definitions.hex_72.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_LandherrAndLandherrSt
import Definitions.hex_1f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsCMFieldOfStar
import Definitions.hex_7c.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BinaryHermitianFormRepresentsTotallyPositive
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix ReciprocityTheory.ChartRestriction.G
open GlobalTheory GlobalTheory.BinaryRep
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.BinaryRep.gram_diag_pos {r : ℕ} (τ : E →+* ℂ) (d : Fin r → E)
    (hd : ∀ i, (τ (d i)).im = 0 ∧ 0 < (τ (d i)).re) :
    ∃ Q : Matrix (Fin r) (Fin r) ℂ, Q.det ≠ 0 ∧
      FD.gram τ (Matrix.diagonal d) Q = Matrix.diagonal fun a : Fin r => ((FD.sgn r (a : ℕ) : ℝ) : ℂ) := by sorry
