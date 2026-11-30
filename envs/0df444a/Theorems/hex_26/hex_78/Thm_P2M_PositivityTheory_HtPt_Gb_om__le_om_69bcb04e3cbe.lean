-- Prove2me | Theorems.hex_26.hex_78.Thm_P2M_PositivityTheory_HtPt_Gb_om__le_om_69bcb04e3cbe
-- name    : P2M_PositivityTheory_HtPt_Gb_om__le_om_69bcb04e3cbe
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T09:01:31.471426+00:00
-- url     : https://prove2.me/theorems/267809ac-92a9-5612-b087-0ad473691004
-- title:
--   P2 M Positivity Theory Ht Pt Gb om  le om 69bcb04e3cbe: P2 M Positivity Theory Ht Pt Gb om  le om 69bcb04e3cbe
-- statement:
--   The P2 M Positivity Theory Ht Pt Gb om  le om 69bcb04e3cbe construction uses the P2 M Positivity Theory Ht Pt Gb om  le om 69bcb04e3cbe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/GeneratesDiffMap.lean#L21-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/GeneratesDiffMap.lean#L21-L26

import Definitions.hex_09.hex_d5.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LeadMinor
import Definitions.hex_7f.hex_34.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DifferentGeneratorDualIntegral
import Definitions.hex_ea.hex_d2.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GeneratesDiffMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Gb
open Module NumberField GlobalTheory.CompanionTheory.Ar.HT TensorProduct
variable {A K : Type} [CommRing A] [Field K] [Algebra A K] {E : Type} [Field E] [NumberField E]
  {c : E ≃+* E} {p R N : ℕ}
  {Ω : Type} [AddCommGroup Ω] [Module K Ω] [Module A Ω] [IsScalarTower A K Ω]
  {D : HTChart A K c p R N Ω}
  {C O : Type} [Field C] [CommRing O] [Algebra O C] {κ' : O}
  {V Ω' : Type} [AddCommGroup V] [Module C V] [Module O V] [IsScalarTower O C V]
  [AddCommGroup Ω'] [Module C Ω'] [Module O Ω'] [IsScalarTower O C Ω']
  {φ : A →+* O} {P : HTPoint C O c κ' N V Ω'} {ι : D.om →ₛₗ[φ] Ω'}

theorem P2M_PositivityTheory_HtPt_Gb_om__le_om_69bcb04e3cbe (D : HTChart A K c p R N Ω) : D.om' ≤ D.om := by sorry

alias «PositivityTheory».«HtPt».«Gb».«om'_le_om» := P2M_PositivityTheory_HtPt_Gb_om__le_om_69bcb04e3cbe
