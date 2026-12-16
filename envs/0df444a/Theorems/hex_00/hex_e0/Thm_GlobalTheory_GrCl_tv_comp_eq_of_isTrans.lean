-- Prove2me | Theorems.hex_00.hex_e0.Thm_GlobalTheory_GrCl_tv_comp_eq_of_isTrans
-- name    : GlobalTheory.GrCl.tv_comp_eq_of_isTrans
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T20:58:54.00286+00:00
-- url     : https://prove2.me/theorems/00e06813-f03d-55af-9634-97a615276089
-- title:
--   Gr Cl: tv comp eq of is Trans
-- statement:
--   The Gr Cl construction uses the tv comp eq of is Trans property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsLatticeCoordinatesStep.lean#L179-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsLatticeCoordinatesStep.lean#L179-L187

import Mathlib
import Definitions.hex_44.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompGvec
import Definitions.hex_6f.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRefinedCocycleEmbedding
import Definitions.hex_0c.hex_32.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TanEvLinearCombination
import Definitions.hex_8e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueTangentOfValues
import Definitions.hex_ca.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TanEvBaseChange
import Definitions.hex_63.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsCommonModOfIsDiag
import Definitions.hex_a7.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLatticeCoordinatesStep
import Theorems.hex_80.hex_1f.Thm_GlobalTheory_AnalyticHom_le_preimage_mono
import Theorems.hex_ff.hex_8c.Thm_GlobalTheory_CubeValues_le_preimage_inf
import Theorems.hex_d1.hex_a1.Thm_GlobalTheory_CxPts_ev_res
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_44.hex_29.Thm_GlobalTheory_FlagMod_le_preimage_inf
import Theorems.hex_44.hex_8d.Thm_GlobalTheory_KS_PtDual_ev_res
import Theorems.hex_d8.hex_52.Thm_GlobalTheory_PsiAbelian_ev_res
import Theorems.hex_8f.hex_1f.Thm_GlobalTheory_SS_WtRat_ev_appLE
import Theorems.hex_c6.hex_14.Thm_GlobalTheory_SS_WtRat_ev_res
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_0c.hex_25.Thm_GlobalTheory_ZH_TorsFrame_le_preimage_inf
import Theorems.hex_32.hex_fb.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_tr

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
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory GlobalTheory.LocM GlobalTheory.LieMet GlobalTheory.DRFlag GlobalTheory.GrCl
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.FlagMod (ev tanPull ev_res ev_appLE le_preimage_inf le_preimage_map le_preimage_mono)
open GlobalTheory.Twist (resM resM_resM app_resM)
open GlobalTheory GlobalTheory.GrCl
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}

theorem GlobalTheory.GrCl.tv_comp_eq_of_isTrans {Dw : Datum H} {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ}
    {Y : LocalSystem Xo p W} {i₀ i : Idx H p} {Z : Mdl Y i₀} (hc : i.c.F ≤ Z.i.c.F) {τ τ₀ : (Y Z.i).X ⟶ (Y i).X}
    {mu : SABMap (Y Z.i).t (Y i).t τ} {mu₀ : SABMap (Y Z.i).t (Y i).t τ₀} (tr : LocM.IsTrans i Z.i τ mu)
    (tr₀ : LocM.IsTrans i Z.i τ₀ mu₀) {K : Type} [Field K] (z : Sp K ⟶ Z.X) (hz : Set.range z ⊆ Z.opn)
    (v : TanM (z ≫ Z.π) (Y Z.i).t.G) : (tv v).left ≫ mu.φ = (tv v).left ≫ mu₀.φ := by sorry
