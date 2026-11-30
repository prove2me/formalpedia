-- Prove2me | Theorems.hex_1f.hex_46.Thm_GlobalTheory_SmGL_cls_exact
-- name    : GlobalTheory.SmGL.cls_exact
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T02:01:31.454348+00:00
-- url     : https://prove2.me/theorems/1f46b69b-8bc5-5169-b64f-9eb0dcf161e0
-- title:
--   Sm GL: cls exact
-- statement:
--   The Sm GL construction uses the cls exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/NontrivialOfIrreducible.lean#L256-L263
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/NontrivialOfIrreducible.lean#L256-L263

import Mathlib
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_8f.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NotInSupportOfSubsingleton
import Definitions.hex_3c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JhMultSubAddQuot
import Definitions.hex_84.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NontrivialOfIrreducible
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.JHMult
open GlobalTheory GlobalTheory.SmGL
variable (G : Type) [Group G] [TopologicalSpace G]
attribute [instance] IrrRep.acg IrrRep.mod
variable {G} {V W U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup U] [Module ℂ U]

theorem GlobalTheory.SmGL.cls_exact {π : Representation ℂ G V} {π₁ : Representation ℂ G W} {π₂ : Representation ℂ G U}
    (ι : π₁.IntertwiningMap π) (p : π.IntertwiningMap π₂) (hι : Function.Injective ι)
    (hp : Function.Surjective p) (he : Function.Exact ι p) (h : HasFiniteLength π)
    (h₁ : HasFiniteLength π₁) (h₂ : HasFiniteLength π₂) : cls π h = cls π₁ h₁ + cls π₂ h₂ := by sorry
