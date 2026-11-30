-- Prove2me | Theorems.hex_34.hex_4d.Thm_GlobalTheory_PBFc_evT_usmul
-- name    : GlobalTheory.PBFc.evT_usmul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T23:07:27.453007+00:00
-- url     : https://prove2.me/theorems/344d3669-9cfd-4b74-a4cb-6b1021dd9886
-- title:
--   PBFc: ev T usmul
-- statement:
--   The PBFc construction uses the ev T usmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CrossProductTwistedLeibnizRule.lean#L259-L264
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CrossProductTwistedLeibnizRule.lean#L259-L264

import Mathlib
import Definitions.hex_49.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrossTZeroRight
import Definitions.hex_76.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullAwChainsBijective
import Definitions.hex_d5.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveTotalOfColumns
import Definitions.hex_a7.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrossProductTwistedLeibnizRule
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC GlobalTheory.EtC.CupSpec GlobalTheory.EZ GlobalTheory.PBFc
noncomputable section
open GlobalTheory GlobalTheory.PBFc
variable {R : Type} [CommRing R]

theorem GlobalTheory.PBFc.evT_usmul {X : SimplicialObject Spc} {L : Cx R} {t : ℤ} (c : ℤˣ) (γ : Cochain (totChains R X) L t) (a b : ℕ) (s : ℤ)
    (h : -((a + b : ℕ) : ℤ) + t = s) (U : Scheme.{0}) (y : BSx X a b U) :
    evT (c • γ) a b s h U y = c • evT γ a b s h U y := by sorry
