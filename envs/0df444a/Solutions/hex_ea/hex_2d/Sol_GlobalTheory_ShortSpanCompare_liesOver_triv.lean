-- Prove2me | solution 1 for GlobalTheory.ShortSpanCompare.liesOver_triv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:00:07.627+00:00
-- url     : https://prove2.me/submissions/cbbdb37e-75f5-40d0-b946-0abc2cb3842c

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_36.hex_0f.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_StandardFourierShortSpan
import Definitions.hex_e5.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MultAddMultConjugate
import Definitions.hex_ca.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPowLeHalfPart
import Definitions.hex_74.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_GeometricLiftsOfFrames
import Definitions.hex_eb.hex_88.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HarmAMemSpanShort
import Definitions.hex_e3.hex_06.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NoCommonZeroIffOfSec
import Definitions.hex_5a.hex_74.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ShortSpanUnitOfExactValues
import Theorems.hex_13.hex_9f.Thm_Formalism_L2_Pj_ppx_le_cov
import Theorems.hex_c6.hex_c0.Thm_GlobalTheory_EndDivisible_gs_appLE
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_b0.hex_83.Thm_GlobalTheory_Frames_ChgBC_ppx_le_cov
import Theorems.hex_71.hex_ef.Thm_GlobalTheory_LevelCoverCompare_fin_one_eq
import Theorems.hex_c1.hex_d2.Thm_GlobalTheory_LevelCoverCompare_ptOver_iff_charts
import Theorems.hex_8e.hex_1f.Thm_GlobalTheory_MulFinite_gs_appLE
import Theorems.hex_fb.hex_62.Thm_GlobalTheory_SecGlue_gs_appLE
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_e8.hex_c7.Thm_GlobalTheory_VeryAmplePow_gs_appLE
import Theorems.hex_38.hex_4a.Thm_GlobalTheory_ZH_RatModel_val_one
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_a3.hex_86.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_self
import Theorems.hex_19.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_appLE
import Theorems.hex_39.hex_15.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_compat
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one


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
open GlobalTheory GlobalTheory.ShortSpanCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.AdmissibleHarmonicLattice GlobalTheory.IndefiniteRowSideFullHecke.ReflexNormIndexIdeal GlobalTheory.IndefiniteRowSideFullHecke.NormFactorThetaValue GlobalTheory.IndefiniteRowSideFullHecke.DeltaDatumCombinedCoefficient GlobalTheory.IndefiniteRowSideFullHecke.StandardFourierShortSpan
open GlobalTheory.IndefiniteRowSideFullHecke.LevelSpanSeparation hiding zetaM
open GlobalTheory.IndefiniteRowSideFullHecke.RamifiedCoverPairIsomorphism hiding IsShortRule shortGen ShortInCusp
open GlobalTheory.GenusLatCompare GlobalTheory.LevelCoverCompare GlobalTheory.ShortDatumEq GlobalTheory.ShortValueCompare GlobalTheory.TransferCompare
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l}
namespace GlobalTheory.ShortSpanCompare
theorem _root_.solution {S T : Type} [CommRing S] [Algebra c.F S] [CommRing T] [i : Algebra c.F T] (φ : S →ₐ[c.F] T)
    (y : FrPt Xo c S) (z : FrPt Xo c T) :
    @Cover.LiesOver _ _ _ _ _ _ _ _ _ _ (Cover.triv Xo c) S T _ _ _ i φ.toRingHom z y ↔ FrMap φ y z := by
  refine ⟨?_, ?_⟩
  · rintro ⟨-, h1, h2, pm, ⟨h3, h4⟩, h5⟩
    have h6 := (ptOver_iff_charts h3 _ 1 z.s y.s).2 h5
    refine ⟨(Category.comp_id _).symm.trans h1, fun τ i => (Category.comp_id _).symm.trans (h2 τ i), pm,
      h3.trans (Category.comp_id _), h4, fun J e => fn_ext fun x hx => ?_⟩
    obtain ⟨i, rfl⟩ : ∃ i, J = fun _ => i := ⟨J 0, fin_one_eq J⟩
    have hi : (snd (Over.mk z.x) Xo.univ.t.G).left x ∈ Xo.univ.t.PP.L.U i := Set.mem_iInter.1 hx 0
    refine (gs_appLE pm _ _ e _ x hx _).trans ((h6 _ (𝟙 _) x i i hi hi).trans ?_)
    have := (GlobalTheory.ObjLower.gw_idIso Xo.univ.t.PP.L (𝟙 _ ≫ (snd (Over.mk z.x) Xo.univ.t.G).left) x i i hi hi).trans
      (gm_self Xo.univ.t.PP.isLB _ x hi)
    refine (congrArg (fun u => (u ^ (1 : ℤ)).val * _) this).trans ?_
    rw [one_zpow, Units.val_one]
    exact _root_.one_mul _
  · rintro ⟨k1, k2, pn, k3, k4, k5⟩
    have h3 : pn ≫ (snd (Over.mk y.x) Xo.univ.t.G).left = (snd (Over.mk z.x) Xo.univ.t.G).left ≫ 𝟙 _ :=
      k3.trans (Category.comp_id _).symm
    refine ⟨φ.comp_algebraMap, (Category.comp_id _).trans k1, fun τ i => (Category.comp_id _).trans (k2 τ i), pn,
      ⟨h3, k4⟩, (ptOver_iff_charts h3 _ 1 z.s y.s).1 fun Z r x i j hi hj => ?_⟩
    have a : r x ∈ (PPx z.x).U fun _ => i := Set.mem_iInter.2 fun _ => hi
    have a' : r x ∈ (PPx z.x).U fun _ => j := Set.mem_iInter.2 fun _ => hj
    have e := ppx_le_cov pn k3 fun _ => i
    refine (gs_appLE pn _ _ e r x a _).symm.trans ((congrArg (gs r x _) (k5 _ e)).trans
      ((gs_compat z.s r x a a').trans (congrArg (fun u : _ˣ => u.val * _) ?_)))
    refine (gm_linComb Xo.univ.t.PP.L (fun _ : Fin 1 => (snd (Over.mk z.x) Xo.univ.t.G).left) (fun _ => 1) r x _ _
      a a').trans ?_
    rw [Fin.prod_univ_one]
    exact congrArg (· ^ (1 : ℤ)) (GlobalTheory.ObjLower.gw_idIso _ _ x i j hi hj).symm
end GlobalTheory.ShortSpanCompare
