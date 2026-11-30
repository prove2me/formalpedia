-- Prove2me | Theorems.hex_35.hex_ae.Thm_GlobalTheory_MinorNorm_fock_del
-- name    : GlobalTheory.MinorNorm.fock_del
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-24T22:27:11.875224+00:00
-- url     : https://prove2.me/theorems/35ae8f4e-ad08-45a4-b1fc-589189872c4e
-- title:
--   Minor Norm: fock del
-- statement:
--   The Minor Norm construction uses the fock del property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PolarisationOperatorApplyVariable.lean#L779-L814
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PolarisationOperatorApplyVariable.lean#L779-L814

import Mathlib
import Definitions.hex_ae.hex_14.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_BottomMinor
import Definitions.hex_1f.hex_25.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PolarisationOperatorApplyVariable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix Finset
noncomputable section
open GlobalTheory GlobalTheory.MinorNorm
open GlobalTheory.IndefiniteRowSideFullHecke.CornerMinors
variable {l : ℕ}
variable {σ : Type} (v : Fin l → Fin l → σ)
variable {v}

theorem GlobalTheory.MinorNorm.fock_del (hv : ∀ r c s e, v r c = v s e → r = s ∧ c = e) (a : Fin l → ℕ)
    (ha : Antitone a) : Formalism.E.fock (del v a) (del v a) = ((hookProd a : ℚ) : ℂ) := by sorry
