-- Prove2me | Theorems.hex_3b.hex_05.Thm_P2M_PositivityTheory_HtPt_Famproj_smul_mem_om__46cdba5b056e
-- name    : P2M_PositivityTheory_HtPt_Famproj_smul_mem_om__46cdba5b056e
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:47:03.890122+00:00
-- url     : https://prove2.me/theorems/3b054865-b515-44a4-9b48-0d5394b1a119
-- title:
--   P2 M Positivity Theory Ht Pt Famproj smul mem om  46cdba5b056e: P2 M Positivity Theory Ht Pt Famproj smul mem om  46cdba5b056e
-- statement:
--   The P2 M Positivity Theory Ht Pt Famproj smul mem om  46cdba5b056e construction uses the P2 M Positivity Theory Ht Pt Famproj smul mem om  46cdba5b056e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/FamprojAlg.lean#L239-L240
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/FamprojAlg.lean#L239-L240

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

theorem P2M_PositivityTheory_HtPt_Famproj_smul_mem_om__46cdba5b056e {x : V} (hx : x ∈ D.om) : ((p : A) ^ R) • x ∈ D.om' := by sorry

alias «PositivityTheory».«HtPt».«Famproj».«smul_mem_om'» := P2M_PositivityTheory_HtPt_Famproj_smul_mem_om__46cdba5b056e
