-- Prove2me | Theorems.hex_1e.hex_95.Thm_GlobalTheory_CoefSpace_Conj_kset_eq
-- name    : GlobalTheory.CoefSpace.Conj.kset_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:48:20.789282+00:00
-- url     : https://prove2.me/theorems/1e952333-d9a4-5741-be4a-99cf24f3c03a
-- title:
--   Conj: kset eq
-- statement:
--   The Conj construction uses the kset eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsHCTypeUConj.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsHCTypeUConj.lean#L17-L18

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_db.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RhoCompactTwiceEqOfSignBlockOrdered
import Definitions.hex_8e.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHCTypeUConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.MainNotions.S
open GlobalTheory GlobalTheory.CoefSpace GlobalTheory.CoefSpace.Conj
variable {k : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {π : Matrix (Fin k) (Fin k) ℂ → (H →L[ℂ] H)}

theorem GlobalTheory.CoefSpace.Conj.kset_eq (k : ℕ) : Formalism.REAL.Kset (allPos k) = (Matrix.unitaryGroup (Fin k) ℂ : Set _) := by sorry
