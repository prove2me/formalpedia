-- Prove2me | Theorems.hex_31.hex_de.Thm_Formalism_FourierDecayAlt_P_CutMP_TVCrdAlg_cont_top
-- name    : Formalism.FourierDecayAlt.P.CutMP.TVCrdAlg.cont_top
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T21:54:50.433153+00:00
-- url     : https://prove2.me/theorems/31de5ea2-bdc9-5995-aa1f-21d5ac12d14c
-- title:
--   TVCrd Alg: cont top
-- statement:
--   The TVCrd Alg construction uses the cont top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDACapTodaVCrdAlg.lean#L21-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDACapTodaVCrdAlg.lean#L21-L50

import Definitions.hex_db.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDACapTodaVCut
import Definitions.hex_30.hex_8d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDACapTodaVCrdAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.TVCrdAlg
variable {R : Type*} [Ring R]

theorem Formalism.FourierDecayAlt.P.CutMP.TVCrdAlg.cont_top (D e : ℕ → R) (hDe : ∀ i j, i + 1 ≤ j → D j * e i = e i * D j)
    (hee : ∀ i j, e i * e j = e j * e i) :
    ∀ n a, cont D e a (n + 2) = cont D e (a + 1) (n + 1) * D a - e (a + 1) * cont D e (a + 2) n
  := by sorry
