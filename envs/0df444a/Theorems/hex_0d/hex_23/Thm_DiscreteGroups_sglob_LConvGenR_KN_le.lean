-- Prove2me | Theorems.hex_0d.hex_23.Thm_DiscreteGroups_sglob_LConvGenR_KN_le
-- name    : DiscreteGroups.sglob.LConvGenR.KN_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T09:08:39.728134+00:00
-- url     : https://prove2.me/theorems/0d235dbd-bded-570a-a7db-b40cf4b5ffc4
-- title:
--   LConv Gen R: KN le
-- statement:
--   The LConv Gen R construction uses the KN le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/NeTopOfConj.lean#L45-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/NeTopOfConj.lean#L45-L63

import Definitions.hex_12.hex_68.Def_Development_DiscreteGroups_GlobalIrreducibility_KUSStable
import Definitions.hex_bb.hex_f9.Def_Development_DiscreteGroups_GlobalIrreducibility_NeTopOfConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.Whittaker Matrix DiscreteGroups.sglob.LConvGenM
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConvGenR
variable {k : Type} [Field k] {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
variable (π : Representation ℂ (GL (Fin n) k) V) (ψ : AddChar k Circle)

theorem DiscreteGroups.sglob.LConvGenR.KN_le (j : ℕ) (hj : j < n) (hj1 : 1 ≤ j) (η : Fin n → k) (hη : ∀ c, dotj j η c = c (i0 j hj hj1)) :
    KN π ψ j ≤ KN π ψ (j + 1) ⊔ KUS π ψ j Finset.univ η := by sorry
