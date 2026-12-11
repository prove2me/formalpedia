-- Prove2me | Theorems.hex_09.hex_10.Thm_GlobalTheory_GenCoef_LduLead_entry_lead
-- name    : GlobalTheory.GenCoef.LduLead.entry_lead
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T12:48:43.53977+00:00
-- url     : https://prove2.me/theorems/0910bdac-3cb0-5f94-8369-7e5edd5dac4a
-- title:
--   Ldu Lead: entry lead
-- statement:
--   The Ldu Lead construction uses the entry lead property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericGaussFactorisationCoeffSmulInjective.lean#L84-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericGaussFactorisationCoeffSmulInjective.lean#L84-L159

import Mathlib
import Definitions.hex_57.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowSubst
import Definitions.hex_f2.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericGaussFactorisationCoeffSmulInjective
import Theorems.hex_3c.hex_10.Thm_Formalism_FourierDecayAlt_P_Mx3_ord
import Theorems.hex_48.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx4_ord
import Theorems.hex_d4.hex_4f.Thm_Formalism_GM_MeanGammaLemmas_entry_lead
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.GradedWeylDivisibility GlobalTheory.GenCoef
open GlobalTheory GlobalTheory.GenCoef GlobalTheory.GenCoef.LduLead
variable (O : Type) [CommRing O] (N : ℕ)

theorem GlobalTheory.GenCoef.LduLead.entry_lead [Nontrivial O] (a b : Fin N) :
    (ord N).degree (lduHom O N (X (a, b))) = lead N (a, b) ∧
      (ord N).Monic (lduHom O N (X (a, b))) := by sorry
