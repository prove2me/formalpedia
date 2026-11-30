-- Prove2me | Theorems.hex_3e.hex_e1.Thm_P2M_GlobalTheory_AdmLoc_SameSS_of_exact__44dd2ac5e315
-- name    : P2M_GlobalTheory_AdmLoc_SameSS_of_exact__44dd2ac5e315
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:44:12.199162+00:00
-- url     : https://prove2.me/theorems/3ee169ce-16b5-45b0-9dcb-b66fe060b92b
-- title:
--   P2 M Global Theory Adm Loc Same SS of exact  44dd2ac5e315: P2 M Global Theory Adm Loc Same SS of exact  44dd2ac5e315
-- statement:
--   The P2 M Global Theory Adm Loc Same SS of exact  44dd2ac5e315 construction uses the P2 M Global Theory Adm Loc Same SS of exact  44dd2ac5e315 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsSeriesOfExact.lean#L216-L224
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsSeriesOfExact.lean#L216-L224

import Mathlib
import Definitions.hex_98.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MkMemAdmissibleAtIffCocycle
import Definitions.hex_29.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSeriesOfExact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdmLoc
variable {O G : Type} [CommRing O] [Group G]
variable {M M' A A' C C' : Type} [AddCommGroup M] [Module O M] [AddCommGroup M'] [Module O M']
  [AddCommGroup A] [Module O A] [AddCommGroup A'] [Module O A']
  [AddCommGroup C] [Module O C] [AddCommGroup C'] [Module O C']
variable {π : Representation O G M} {π' : Representation O G M'} {α : Representation O G A}
  {α' : Representation O G A'} {γ : Representation O G C} {γ' : Representation O G C'}

theorem P2M_GlobalTheory_AdmLoc_SameSS_of_exact__44dd2ac5e315 {f : A →ₗ[O] M} {p : M →ₗ[O] C}
    (ef : ∀ g x, f (α g x) = π g (f x)) (ep : ∀ g x, p (π g x) = γ g (p x))
    (hf : Function.Injective f) (hp : Function.Surjective p) (H : Function.Exact f p)
    (h : IsFiniteLength (MonoidAlgebra O G) π.asModule) : SameSS π (α.prod γ) := by sorry

alias «GlobalTheory».«AdmLoc».«SameSS».«of_exact'» := P2M_GlobalTheory_AdmLoc_SameSS_of_exact__44dd2ac5e315
