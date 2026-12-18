-- Prove2me | solution 1 for GlobalTheory.RowLeftInv.odd_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T00:19:59.296752+00:00
-- url     : https://prove2.me/submissions/50e94098-1575-4e73-8066-257f1fd52dc2

import Mathlib
import Definitions.hex_e1.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsRealFam
import Definitions.hex_ef.hex_12.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCombAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_40.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_QEqColPer
import Definitions.hex_45.hex_76.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlatBFSource
import Definitions.hex_d9.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InnermostIntegrandLeftPeriodInvariantLargeDepth
import Theorems.hex_64.hex_04.Thm_GlobalTheory_RowLeftInv_rowGrp_odd
import Theorems.hex_c1.hex_1e.Thm_GlobalTheory_RowLeftInv_biL_conAt
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_e8.hex_61.Thm_Formalism_FourierDecayAlt_P_Mx3_top
import Theorems.hex_82.hex_00.Thm_Formalism_FourierDecayAlt_P_Mx4_top
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_d6.hex_b5.Thm_GlobalTheory_FinPl_HandInvPf_handInv
import Theorems.hex_7f.hex_a4.Thm_GlobalTheory_HeckeParts_CentralRel_top
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_af.hex_98.Thm_GlobalTheory_Unf_VolExist_nonempty_volN


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.RowUnf GlobalTheory.RowChain GlobalTheory.SeeSaw GlobalTheory.RowVal GlobalTheory.RowReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.RowLeftInv
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc}
variable (W : G.Weil) {t : T} {M : GlobalTheory.FunObj.Vol G} (hM : M.Is t)
namespace GlobalTheory.RowLeftInv
theorem _root_.solution (Φ : SchDown G t) (hΦ : ∀ j, IsThetaFunO W.ψ _ _ (Φ j)) (h : Pts G) (i σ : ℕ)
    (hi : i + 2 * (σ + 1) + 2 = D.R.m) (r) (hr : r ∈ rowGrp G (i + 1)) (ψ : GA D (G.V (.top i)) → ℂ)
    (hψ : GlobalTheory.Unf.IsContAut _ ψ) :
    biL W M t i ψ (conAt W hM Φ (Function.update h (i + 1) (r * h (i + 1))) i) = biL W M t i ψ (conAt W hM Φ h i) := by
  rw [biL_conAt W hM i σ hi Φ hΦ ψ hψ, biL_conAt W hM i σ hi Φ hΦ ψ hψ, Function.update_self,
    Function.update_of_ne (show i ≠ i + 1 by omega), Function.update_of_ne (show i + 1 + 1 ≠ i + 1 by omega)]
  rw [rowGrp_odd (i + 1) (σ + 1) (by omega)] at hr
  exact (GlobalTheory.FinPl.HandInvPf.handInv D W.ψ σ (besAt G hM i (σ + 1) hi (GlobalTheory.Unf.Inhab.nonempty_volN _).some)
    (jacAt G hM (i + 1) (σ + 1) (by omega)) (besAt G hM (i + 1 + 1) σ (by omega) (GlobalTheory.Unf.Inhab.nonempty_volN _).some)
    _ _ _ _ _ _ (hΦ ⟨i, by omega⟩) (hΦ ⟨i + 1, by omega⟩) ψ hψ _ _ _).1 r hr
end GlobalTheory.RowLeftInv
