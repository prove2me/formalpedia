-- Prove2me | solution 1 for GlobalTheory.AmpleSymModel.hyp_ell
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-07T19:32:59.076454+00:00
-- url     : https://prove2.me/submissions/73323c15-606d-43c0-b17a-7ba0d1b7616a

import Mathlib
import Definitions.hex_db.hex_d0.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_AmpleVanishingSym
import Definitions.hex_64.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IffAmpleVanishing_932a67836d85ffee
import Definitions.hex_32.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsLeNatCastNeZero
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_c8.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_IsRelAcyclicPolAVBase
import Theorems.hex_91.hex_03.Thm_GlobalTheory_VeryAmplePow_ample
import Theorems.hex_2f.hex_e2.Thm_GlobalTheory_WeierstrassCurve_ellPolAV_g
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.WeierstrassCurve.ellPolAV_g



set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CxForm (IsRelAcyclic)
open GlobalTheory GlobalTheory.AbLaw GlobalTheory.RelAcyclicAmple
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AmpleSymModel
namespace GlobalTheory.AmpleSymModel
theorem _root_.solution {K : Type} [Field K] (W : WeierstrassCurve K) [W.IsElliptic] :
    IsAbelianScheme (WeierstrassCurve.ellPolAV W).A ∧ (WeierstrassCurve.ellPolAV W).g = 1 ∧
      (WeierstrassCurve.ellPolAV W).L.IsLB ∧
      Out.RelAmple (WeierstrassCurve.ellPolAV W).A (WeierstrassCurve.ellPolAV W).L ∧
      Out.Sym (WeierstrassCurve.ellPolAV W).A (WeierstrassCurve.ellPolAV W).L :=
  ⟨(WeierstrassCurve.ellPolAV W).isAb, WeierstrassCurve.ellPolAV_g W, (WeierstrassCurve.ellPolAV W).isLB,
    (WeierstrassCurve.ellPolAV W).ample, (WeierstrassCurve.ellPolAV W).sym⟩
end GlobalTheory.AmpleSymModel
