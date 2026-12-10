-- Prove2me | Theorems.hex_1e.hex_bf.Thm_GlobalTheory_DRFlag_mem_range_spMap_away
-- name    : GlobalTheory.DRFlag.mem_range_spMap_away
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T05:14:18.64466+00:00
-- url     : https://prove2.me/theorems/1ebf0bb1-fd05-5fca-a852-677bae88eda9
-- title:
--   DRFlag: mem range sp Map away
-- statement:
--   The DRFlag construction uses the mem range sp Map away property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsAtlasRefiningCocycle.lean#L38-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsAtlasRefiningCocycle.lean#L38-L40

import Mathlib
import Definitions.hex_af.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AffineOpenChartCompStructureEqSpMap
import Definitions.hex_f9.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAtlasRefiningCocycle
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_80.hex_1f.Thm_GlobalTheory_AnalyticHom_le_preimage_mono
import Theorems.hex_ff.hex_8c.Thm_GlobalTheory_CubeValues_le_preimage_inf
import Theorems.hex_d1.hex_a1.Thm_GlobalTheory_CxPts_ev_res
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_7f.hex_ff.Thm_GlobalTheory_FlagMod_ev_spMap
import Theorems.hex_27.hex_3e.Thm_GlobalTheory_FlagMod_le_preimage_comp
import Theorems.hex_44.hex_29.Thm_GlobalTheory_FlagMod_le_preimage_inf
import Theorems.hex_80.hex_9a.Thm_GlobalTheory_FlagMod_mem_initSpan
import Theorems.hex_75.hex_97.Thm_GlobalTheory_FrameCmp_ev_spMap
import Theorems.hex_44.hex_8d.Thm_GlobalTheory_KS_PtDual_ev_res
import Theorems.hex_d8.hex_52.Thm_GlobalTheory_PsiAbelian_ev_res
import Theorems.hex_0b.hex_fe.Thm_GlobalTheory_SS_WeakNeronEx_spMap_ev
import Theorems.hex_c6.hex_14.Thm_GlobalTheory_SS_WtRat_ev_res
import Theorems.hex_ee.hex_00.Thm_GlobalTheory_SS_WtRat_ev_spMap
import Theorems.hex_db.hex_bd.Thm_GlobalTheory_Toroidal_IsMonomial_tau
import Theorems.hex_31.hex_97.Thm_GlobalTheory_UnifDifferential_le_preimage_comp
import Theorems.hex_0c.hex_25.Thm_GlobalTheory_ZH_TorsFrame_le_preimage_inf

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
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.LieMet GlobalTheory.DRFlag
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.FlagMod (ev tau tau_le spMap_ev ev_res ev_spMap le_preimage_inf le_preimage_map le_preimage_mono le_preimage_comp tanPull initSpan mem_initSpan)
open GlobalTheory GlobalTheory.DRFlag

theorem GlobalTheory.DRFlag.mem_range_spMap_away {R : Type} [CommRing R] (g : R) (x : PrimeSpectrum R) :
    x ∈ Set.range (spMap (algebraMap R (Localization.Away g))) ↔ g ∉ x.asIdeal := by sorry
