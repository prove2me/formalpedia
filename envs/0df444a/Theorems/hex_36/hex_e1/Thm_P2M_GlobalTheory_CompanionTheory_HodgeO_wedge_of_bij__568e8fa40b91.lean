-- Prove2me | Theorems.hex_36.hex_e1.Thm_P2M_GlobalTheory_CompanionTheory_HodgeO_wedge_of_bij__568e8fa40b91
-- name    : P2M_GlobalTheory_CompanionTheory_HodgeO_wedge_of_bij__568e8fa40b91
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:29:31.790471+00:00
-- url     : https://prove2.me/theorems/36e120f3-3844-5406-81d1-844131af40ec
-- title:
--   P2 M Global Theory Companion Theory Hodge O wedge of bij  568e8fa40b91: P2 M Global Theory Companion Theory Hodge O wedge of bij  568e8fa40b91
-- statement:
--   The P2 M Global Theory Companion Theory Hodge O wedge of bij  568e8fa40b91 construction uses the P2 M Global Theory Companion Theory Hodge O wedge of bij  568e8fa40b91 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WedgeTransport.lean#L62-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WedgeTransport.lean#L62-L69

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_e2.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WedgeTransport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HodgeO
variable {R : Type} [CommRing R]
variable {C C' : Type} [Category.{0} C] [Category.{0} C'] {F : C ⥤ CommAlgCat.{0} R}
  {F' : C' ⥤ CommAlgCat.{0} R}

theorem P2M_GlobalTheory_CompanionTheory_HodgeO_wedge_of_bij__568e8fa40b91 (m : CoefMap (RingHom.id R) F F') (h₁ : Function.Bijective m.pull1)
    (h₂ : Function.Bijective m.pull2) (h : Wedge F') : Wedge F := by sorry

alias «GlobalTheory».«CompanionTheory».«HodgeO».«wedge_of_bij'» := P2M_GlobalTheory_CompanionTheory_HodgeO_wedge_of_bij__568e8fa40b91
