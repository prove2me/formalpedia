-- Prove2me | Theorems.hex_33.hex_b1.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_leadingTermLemmas_initSeg_emb
-- name    : Formalism.InvariantFactorPaths.GelfandTsetlinBases.leadingTermLemmas.initSeg_emb
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T07:40:01.509242+00:00
-- url     : https://prove2.me/theorems/33b1b240-30e2-4d5e-9c6f-31b6b0f0ddf4
-- title:
--   leading Term Lemmas: init Seg emb
-- statement:
--   The leading Term Lemmas construction uses the init Seg emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/JacobiPathWeights/JacobiMinorProofs/LinearIndependentOfLead.lean#L339-L349
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/JacobiPathWeights/JacobiMinorProofs/LinearIndependentOfLead.lean#L339-L349

import Mathlib
import Definitions.hex_3a.hex_97.Def_Formalism_ThetaLogCoordinates_JacobiPathWeights_StatementA
import Definitions.hex_df.hex_e1.Def_Lemmata_GeneralBFactRightFurther_Imports
import Definitions.hex_d1.hex_f1.Def_Formalism_ThetaLogCoordinates_JacobiPathWeights_JacobiMinorProofs_LinearIndependentOfLead
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Finset MvPolynomial
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.GelfandTsetlinBases
open Formalism.InvariantFactorPaths.GelfandTsetlinBases.leadingTermLemmas
variable {n : ℕ}

theorem Formalism.InvariantFactorPaths.GelfandTsetlinBases.leadingTermLemmas.initSeg_emb {h k : ℕ} (hh : h ≤ n) (hk : (initSeg n h).card = k) (i : Fin k) :
    ((initSeg n h).orderEmbOfFin hk i).val = i.val := by sorry
