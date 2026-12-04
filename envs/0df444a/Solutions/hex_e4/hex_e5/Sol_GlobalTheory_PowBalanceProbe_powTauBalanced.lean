-- Prove2me | solution 1 for GlobalTheory.PowBalanceProbe.powTauBalanced
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:42:14.444744+00:00
-- url     : https://prove2.me/submissions/bff03dc5-1f8d-4123-ad81-aad9c2915c78

import Mathlib
import Definitions.hex_70.hex_a0.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_DiagonalPowerBalanced
import Definitions.hex_b5.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BoxTauBalOfLinear
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_90.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LocGenOfTrivial
import Definitions.hex_4e.hex_33.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LocZeroTranslDiffComp
import Definitions.hex_a9.hex_48.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TauBalOfSubsingleton
import Definitions.hex_d5.hex_07.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_RosatiAdjOfPoints
import Definitions.hex_1a.hex_2b.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_ExistsPowWithAction
import Definitions.hex_5c.hex_27.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_InhTate
import Definitions.hex_2a.hex_e5.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_PremisesMetRankOne
import Theorems.hex_41.hex_1a.Thm_GlobalTheory_PowBalanceProbe_hom_and_adjoint
import Theorems.hex_61.hex_f0.Thm_GlobalTheory_BoxTauLin_isMonHom_of_coord
import Theorems.hex_2d.hex_cd.Thm_GlobalTheory_MatDeg_tauBal_of_subsingleton
import Theorems.hex_e4.hex_6d.Thm_GlobalTheory_PowActProbe_isMonHom_of_coord
import Theorems.hex_05.hex_04.Thm_GlobalTheory_TauBalBox_tauBal_pow
import Theorems.hex_ec.hex_9f.Thm_GlobalTheory_globalFns_holds
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CechPic GlobalTheory.TripleProd GlobalTheory.IndefiniteRowSideFullHecke.DiagonalPowerBalanced
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PowBalanceProbe
variable {R : Type} [CommRing R] [IsDomain R]
namespace GlobalTheory.PowBalanceProbe
theorem _root_.solution : PowTauBalanced := by
  intro R _ _ D D' n p f g a a' F G A A' hF hG hA hA' ca ca' hT
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : Subsingleton D'.X := p.xe.toEquiv.subsingleton
    exact GlobalTheory.MatDeg.tauBal_of_subsingleton D' F G A A'
  · intro u hu
    obtain ⟨hf, hg, hr⟩ := hom_and_adjoint p ⟨0, hn⟩ hF hG u hu
    exact GlobalTheory.TauBalBox.tauBal_pow GlobalTheory.globalFns_holds R n D D' p f g F G hf hg
      (GlobalTheory.BoxTauLin.isMonHom_of_coord p.pw f F hF) (GlobalTheory.BoxTauLin.isMonHom_of_coord p.pw g G hG) hF hG hr
      a a' A A' hA hA' ca ca' hT u hu
end GlobalTheory.PowBalanceProbe
