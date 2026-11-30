-- Prove2me | Theorems.hex_30.hex_64.Thm_GlobalTheory_Published_exists_frame_of_hasSignature
-- name    : GlobalTheory.Published.exists_frame_of_hasSignature
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:54:22.492598+00:00
-- url     : https://prove2.me/theorems/30647e6d-8063-56e7-9cb7-3817e7ef566d
-- title:
--   Published: exists frame of has Signature
-- statement:
--   The Published construction uses the exists frame of has Signature property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/DsExistsOfDiscreteSeriesExists.lean#L22-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/DsExistsOfDiscreteSeriesExists.lean#L22-L56

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_9d.hex_eb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DiscreteSeriesUpqExistsIffDsExists_9f0bd1a8d54ec461
import Definitions.hex_59.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DsExistsOfDiscreteSeriesExists_0140fb83f6ff0c4c
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta
noncomputable section
open GlobalTheory GlobalTheory.Published
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.Published.exists_frame_of_hasSignature {n p q : ℕ} {J : Matrix (Fin n) (Fin n) ℂ} (hJ : Formalism.UG.HasSignature J p q)
    (ε : Fin n → Bool) (hp : (Finset.univ.filter fun a => ε a = true).card = p)
    (hq : (Finset.univ.filter fun a => ε a = false).card = q) :
    ∃ A : Matrix (Fin n) (Fin n) ℂ, IsUnit A ∧ Aᴴ * Formalism.REAL.Jm ε * A = J := by sorry
