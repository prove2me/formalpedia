-- Prove2me | Theorems.hex_2b.hex_01.Thm_P2M_FubiniStudyChowHeightFormula__Adr_tag_pull2_7c448b84a3ec
-- name    : P2M_FubiniStudyChowHeightFormula__Adr_tag_pull2_7c448b84a3ec
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:19:34.745041+00:00
-- url     : https://prove2.me/theorems/2b017948-bc02-54fb-b2b0-ac38cbcb2708
-- title:
--   P2 M Fubini Study Chow Height Formula  Adr tag pull2 7c448b84a3ec: P2 M Fubini Study Chow Height Formula  Adr tag pull2 7c448b84a3ec
-- statement:
--   The P2 M Fubini Study Chow Height Formula  Adr tag pull2 7c448b84a3ec construction uses the P2 M Fubini Study Chow Height Formula  Adr tag pull2 7c448b84a3ec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/TagIso.lean#L230-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/TagIso.lean#L230-L237

import Mathlib
import Definitions.hex_4b.hex_5b.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_CompF
import Definitions.hex_63.hex_e3.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_AcycOfCoprod
import Definitions.hex_a2.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallDescentH1Surjective
import Definitions.hex_c1.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallineH2SmallCoverBijective
import Definitions.hex_d9.hex_6c.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_TagIso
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
open CategoryTheory AlgebraicGeometry DividedPowers
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.PDA
open FubiniStudyChowHeightFormula₂ FubiniStudyChowHeightFormula₂.Adr
universe v u v' u' v'' u''
variable {R : Type} [CommRing R] {I : Ideal R} {X : Scheme.{0}}
  {γ : DividedPowers I} {s : X ⟶ Sp R} {K : Type} {U : K → X.Opens}

theorem P2M_FubiniStudyChowHeightFormula__Adr_tag_pull2_7c448b84a3ec (hcov : ⨆ k, U k = ⊤) (hinf : ∀ k l, ∃ m, U m = U k ⊓ U l) :
    Function.Bijective (CoefMap.restrict (O γ s) (Tag.forget γ s U)).pull2 := by sorry

alias «FubiniStudyChowHeightFormula₂».«Adr».«tag_pull2» := P2M_FubiniStudyChowHeightFormula__Adr_tag_pull2_7c448b84a3ec
