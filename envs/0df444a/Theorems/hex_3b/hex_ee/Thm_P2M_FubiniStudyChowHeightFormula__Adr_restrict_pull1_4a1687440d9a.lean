-- Prove2me | Theorems.hex_3b.hex_ee.Thm_P2M_FubiniStudyChowHeightFormula__Adr_restrict_pull1_4a1687440d9a
-- name    : P2M_FubiniStudyChowHeightFormula__Adr_restrict_pull1_4a1687440d9a
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:04:39.531383+00:00
-- url     : https://prove2.me/theorems/3bee9799-7839-5558-809f-b2f0a4f87034
-- title:
--   P2 M Fubini Study Chow Height Formula  Adr restrict pull1 4a1687440d9a: P2 M Fubini Study Chow Height Formula  Adr restrict pull1 4a1687440d9a
-- statement:
--   The P2 M Fubini Study Chow Height Formula  Adr restrict pull1 4a1687440d9a construction uses the P2 M Fubini Study Chow Height Formula  Adr restrict pull1 4a1687440d9a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/TagIso.lean#L23-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/TagIso.lean#L23-L27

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
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
  {C'' : Type u''} [Category.{v''} C'']

theorem P2M_FubiniStudyChowHeightFormula__Adr_restrict_pull1_4a1687440d9a (F : C ⥤ CommAlgCat.{0} R) (G : C' ⥤ C) (H : C'' ⥤ C') (c : GlobalTheory.CatCoh.H1 F) :
    (CoefMap.restrict (G ⋙ F) H).pull1 ((CoefMap.restrict F G).pull1 c) =
      (CoefMap.restrict F (H ⋙ G)).pull1 c := by sorry

alias «FubiniStudyChowHeightFormula₂».«Adr».«restrict_pull1» := P2M_FubiniStudyChowHeightFormula__Adr_restrict_pull1_4a1687440d9a
