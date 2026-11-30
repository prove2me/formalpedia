-- Prove2me | Theorems.hex_11.hex_f2.Thm_P2M_FubiniStudyChowHeightFormula__Adr_acyc_toSmall_fc562dc6d5e3
-- name    : P2M_FubiniStudyChowHeightFormula__Adr_acyc_toSmall_fc562dc6d5e3
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:04:46.833361+00:00
-- url     : https://prove2.me/theorems/11f270e3-b7ef-5e31-9cb1-6ab6a9daa13d
-- title:
--   P2 M Fubini Study Chow Height Formula  Adr acyc to Small fc562dc6d5e3: P2 M Fubini Study Chow Height Formula  Adr acyc to Small fc562dc6d5e3
-- statement:
--   The P2 M Fubini Study Chow Height Formula  Adr acyc to Small fc562dc6d5e3 construction uses the P2 M Fubini Study Chow Height Formula  Adr acyc to Small fc562dc6d5e3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/TagIso.lean#L148-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/TagIso.lean#L148-L185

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
variable {T : (IsSmall γ s U).FullSubcategory}

theorem P2M_FubiniStudyChowHeightFormula__Adr_acyc_toSmall_fc562dc6d5e3 (hinf : ∀ k l, ∃ m, U m = U k ⊓ U l) (T : (IsSmall γ s U).FullSubcategory) :
    Acyc R (CostructuredArrow (toSmall γ s U) T) := by sorry

alias «FubiniStudyChowHeightFormula₂».«Adr».«acyc_toSmall» := P2M_FubiniStudyChowHeightFormula__Adr_acyc_toSmall_fc562dc6d5e3
