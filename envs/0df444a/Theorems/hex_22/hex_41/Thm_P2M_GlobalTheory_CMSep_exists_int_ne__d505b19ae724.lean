-- Prove2me | Theorems.hex_22.hex_41.Thm_P2M_GlobalTheory_CMSep_exists_int_ne__d505b19ae724
-- name    : P2M_GlobalTheory_CMSep_exists_int_ne__d505b19ae724
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:09:22.598218+00:00
-- url     : https://prove2.me/theorems/2241e606-4554-5e6b-8599-69b5d4f3bea2
-- title:
--   P2 M Global Theory CMSep exists int ne  d505b19ae724: P2 M Global Theory CMSep exists int ne  d505b19ae724
-- statement:
--   The P2 M Global Theory CMSep exists int ne  d505b19ae724 construction uses the P2 M Global Theory CMSep exists int ne  d505b19ae724 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntNe.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntNe.lean#L14-L16

import Mathlib
import Definitions.hex_81.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmTypeSeparatesEmbeddings
import Definitions.hex_32.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PeriodComparison_70ce16d2ffafd38f
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_b0.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntNe
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LatVal GlobalTheory.LatJet
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.RealMult GlobalTheory.CMVal
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CMSep

theorem P2M_GlobalTheory_CMSep_exists_int_ne__d505b19ae724 : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {I : Type} (φ : I → E →+* ℂ), IsCMType φ →
    ∀ i j, i ≠ j → ∃ b : 𝓞 (FR E), φ i ((b : FR E) : E) ≠ φ j ((b : FR E) : E) := by sorry

alias «GlobalTheory».«CMSep».«exists_int_ne'» := P2M_GlobalTheory_CMSep_exists_int_ne__d505b19ae724
