-- Prove2me | solution 1 for GlobalTheory.PlaceInt.MatJac.inv_matV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:59:10.033153+00:00
-- url     : https://prove2.me/submissions/4d8cd91c-bf69-4eab-a4a5-990a037976f6

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_d2.hex_21.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MvPowerSeriesSubstConstTermsLocalAlgHomSpec
import Definitions.hex_03.hex_44.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalGroupLawCompMulNZero
import Definitions.hex_4c.hex_86.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_GermPointsNoConstantTermFirstZero
import Definitions.hex_70.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_DetJacobianFormalModuleMatrixEqConstMulUnit
import Theorems.hex_13.hex_0e.Thm_GlobalTheory_PlaceInt_MatJac_inv_pt
import Theorems.hex_a4.hex_bc.Thm_GlobalTheory_PlaceInt_MatJac_inv_comp
import Theorems.hex_14.hex_ef.Thm_GlobalTheory_PlaceInt_MatJac_evV_eq_ev
import Theorems.hex_03.hex_57.Thm_GlobalTheory_PlaceInt_MatJac_inv_foldr
import Theorems.hex_51.hex_01.Thm_Formalism_MainNotions_LocalQuadraticParts_ClosedAbsoluteShare_const
import Theorems.hex_a7.hex_fb.Thm_GlobalTheory_DerivEndo_cc_pt
import Theorems.hex_69.hex_ac.Thm_GlobalTheory_DerivEndo_noConst_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB IsLocalRing
namespace GlobalTheory.PlaceInt.MatJac
open GlobalTheory.GaugeAdjoint
section General
variable {R : Type} [CommRing R] {d n : ℕ} (G : FGLaw R d)
private theorem comp1_apply_eq_ev_single {k : ℕ} (φ : Pt R 1 d) (z : Pt R k d) (a : Fin d) :
    comp1 φ z a = ev ![z] (φ a) := rfl
end General
section Local
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
  [IsAdicComplete (maximalIdeal V) V] [CharZero V] {d : ℕ}
end Local
end GlobalTheory.PlaceInt.MatJac
end
end

set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB IsLocalRing
open GlobalTheory GlobalTheory.PlaceInt GlobalTheory.PlaceInt.MatJac
open GlobalTheory.GaugeAdjoint
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
  [IsAdicComplete (maximalIdeal V) V] [CharZero V] {d : ℕ}
namespace GlobalTheory.PlaceInt.MatJac
theorem _root_.solution {O : Type} [CommRing O] [StarRing O] (B : FB V d O) {n : ℕ}
    (p : Matrix (Fin n) (Fin n) O) (b : Fin n) :
    Inv B.G (matV B p (fun j => pt V (n := n) d j) b) := by
  unfold matV
  apply inv_foldr
  intro z hz
  rw [List.mem_ofFn] at hz
  obtain ⟨j, rfl⟩ := hz
  have e : compV (B.A.act (p b j)) (pt V (n := n) d j) = comp1 (B.A.act (p b j)) (pt V d j) := by
    funext i
    rw [comp1_apply_eq_ev_single]
    exact evV_eq_ev (GlobalTheory.DerivEndo.noConst_one (GlobalTheory.DerivEndo.cc_pt j)) _
  rw [e]
  exact inv_comp B.G _ (B.A.const _) (B.A.hom _) (inv_pt B.G j)
end GlobalTheory.PlaceInt.MatJac
