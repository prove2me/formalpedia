-- Prove2me | solution 1 for GlobalTheory.FrameCompare.first_cubical_law_iff_clause
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T01:44:24.66854+00:00
-- url     : https://prove2.me/submissions/9058d12e-f86e-4dc5-8ca7-f4abd0de8fcb

import Mathlib
import Definitions.hex_4d.hex_58.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_SymmetricAdjointUnits
import Definitions.hex_4c.hex_31.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FrameBiextDictionarySecondPartialLaw
import Definitions.hex_de.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SecondCubicalLawIffClause
import Theorems.hex_1d.hex_9b.Thm_GlobalTheory_FrameCompare_corr_iff
import Theorems.hex_66.hex_28.Thm_GlobalTheory_FrameCompare_val_unitGen
import Theorems.hex_65.hex_e6.Thm_GlobalTheory_FrameCompare_mk_X
import Theorems.hex_d7.hex_84.Thm_GlobalTheory_FrameCompare_mk_add
import Theorems.hex_a1.hex_14.Thm_GlobalTheory_FrameCompare_val_frAt
import Theorems.hex_6c.hex_1a.Thm_P2M_GlobalTheory_FrameCompare_val_scale__bf9bafd14821
import Theorems.hex_60.hex_06.Thm_P2M_GlobalTheory_FrameCompare_val_cub__691ca6608fdd
import Theorems.hex_15.hex_46.Thm_GlobalTheory_FrameCompare_law_alg
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_1e.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_inv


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
open GlobalTheory GlobalTheory.FrameCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.IndefiniteRowSideFullHecke.JetChartLaws GlobalTheory.IndefiniteRowSideFullHecke.RigidAdjointFrameLaws
open Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.GermD GlobalTheory.FrameBiextId
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt FGLaw)
open MvPolynomial (X)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X0 : Scheme.{0}} (t : SAB H X0)
variable {S : Type} [CommRing S] (x0 : Sp S ⟶ X0) {d : ℕ}

variable {t x0} {j : JetPts t.G x0 d} (e : FrameFam t.G x0 t.PP.L j)
namespace GlobalTheory.FrameCompare
theorem _root_.solution (F : Fin d → PS S 2 d) (ph1 : PS S 3 d) :
    FrameFamilyFirstCubicLaw t.cub e F ph1 ↔ Ph1Clause t x0 d (ptsOf t x0 j) (frEquiv t x0 j e) F ph1 := by
  have hL := t.PP.isLB
  refine forall_congr' fun m => exists_congr fun u => and_congr_right fun _ => ?_
  refine (corr_iff hL _ _).trans (Iff.trans (forall₃_congr fun y J hJ => ?_) (corr_iff hL _ _).symm)
  refine (Eq.congr ((val_mul hJ _ _ _).trans (congrArg₂ (· * ·) (val_mul hJ _ _ _) (val_cub' _ _ _ hJ)))
    ((val_mul hJ _ _ _).trans (congrArg₂ (· * ·) (val_unitGen u _ hJ) rfl))).trans ((law_alg _ _ _ _ _).trans
    (Eq.congr ((val_cub' _ _ _ hJ).trans ?_) ((val_scale' _ _ _ hJ).trans (congrArg₂ (· * ·) rfl
      ((val_mul hJ _ _ _).trans (congrArg₂ (· * ·) (val_frAt e m _ _ _ _ (mk_add m F 0 1) (mk_X m 2) _ hJ)
        ((val_mul hJ _ _ _).trans (congrArg₂ (· * ·)
          ((val_inv _ _).trans (congrArg (·⁻¹) (val_frAt e m _ _ _ _ (mk_X m 0) (mk_X m 2) _ hJ)))
          ((val_inv _ _).trans (congrArg (·⁻¹) (val_frAt e m _ _ _ _ (mk_X m 1) (mk_X m 2) _ hJ)))))))))).symm)
  rw [jptG_ptsOf, jptG_ptsOf, jptG_ptsOf]
end GlobalTheory.FrameCompare
