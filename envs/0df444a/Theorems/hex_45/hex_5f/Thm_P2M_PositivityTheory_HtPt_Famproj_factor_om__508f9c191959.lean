-- Prove2me | Theorems.hex_45.hex_5f.Thm_P2M_PositivityTheory_HtPt_Famproj_factor_om__508f9c191959
-- name    : P2M_PositivityTheory_HtPt_Famproj_factor_om__508f9c191959
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T09:47:47.202389+00:00
-- url     : https://prove2.me/theorems/455f93d6-a1f3-570a-ba4c-da66f773b7a3
-- title:
--   P2 M Positivity Theory Ht Pt Famproj factor om  508f9c191959: P2 M Positivity Theory Ht Pt Famproj factor om  508f9c191959
-- statement:
--   The P2 M Positivity Theory Ht Pt Famproj factor om  508f9c191959 construction uses the P2 M Positivity Theory Ht Pt Famproj factor om  508f9c191959 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/FamprojAlg.lean#L245-L250
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/FamprojAlg.lean#L245-L250

import Mathlib
import Definitions.hex_09.hex_d5.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LeadMinor
import Definitions.hex_ba.hex_e4.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FamprojAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Famproj
open NumberField GlobalTheory.CompanionTheory.Ar.HT
variable {A Ω : Type} [CommRing A] [Field Ω] [Algebra A Ω] {E : Type} [Field E] [NumberField E]
  {c : E ≃+* E} {p R N : ℕ} {V : Type} [AddCommGroup V] [Module Ω V] [Module A V] [IsScalarTower A Ω V]
  (D : HTChart A Ω c p R N V)

theorem P2M_PositivityTheory_HtPt_Famproj_factor_om__508f9c191959 (m : Ideal A) [hm : m.IsPrime] (hp : (p : A) ∉ m) :
    ∃ (N : Type) (_ : AddCommGroup N) (_ : Module A N) (_ : Module.Projective A N)
      (f : D.om' →ₗ[A] N) (g : N →ₗ[A] D.om') (t : A), t ∉ m ∧ ∀ x, g (f x) = t • x := by sorry

alias «PositivityTheory».«HtPt».«Famproj».«factor_om'» := P2M_PositivityTheory_HtPt_Famproj_factor_om__508f9c191959
