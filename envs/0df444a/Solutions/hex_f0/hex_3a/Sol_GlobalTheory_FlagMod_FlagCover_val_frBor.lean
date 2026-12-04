-- Prove2me | solution 1 for GlobalTheory.FlagMod.FlagCover.val_frBor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:09:30.458358+00:00
-- url     : https://prove2.me/submissions/29623b67-30c9-456e-abca-f7fa2b189daa

import Mathlib
import Definitions.hex_97.hex_51.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsAlgHomOfComp
import Definitions.hex_d7.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnitaryWeightExponentVectorSignatureWeightMuZero
import Theorems.hex_63.hex_e8.Thm_GlobalTheory_FlagMod_FlagCover_pt_frBor
import Theorems.hex_5f.hex_41.Thm_GlobalTheory_FlagMod_FlagCover_isVal_val
import Theorems.hex_ce.hex_30.Thm_GlobalTheory_FlagMod_FlagCover_IsVal_eq_val
import Theorems.hex_e5.hex_26.Thm_GlobalTheory_Frames_FramedBaseChange_exists_frMap
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_14.hex_25.Thm_GlobalTheory_Reg_BorelGroupoid_frBor_groupoid
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagMod
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv mkT tanM_ext tv_mem actR)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AllWt (secZ Weight exOf Psi)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β}
open GlobalTheory.FlagMod.FlagCover
variable (X : FlagCover Y) {S S' : Type} [CommRing S] [Algebra c.F S] [CommRing S'] [Algebra c.F S']
variable {X} {e : Ix Dw → ℤ}
open Classical
namespace GlobalTheory.FlagMod.FlagCover
theorem _root_.solution (s : X.SecO e) {t : Ix Dw → Sˣ} {P P₁ : FrPt Xo c S} (h : FrBor t P P₁) :
    val s P₁ = (∏ ix, t ix ^ e ix).val * val s P := by
  refine (IsVal.eq_val fun S' _ _ ψ P₁' h₁ k hz Q t' hQ ht' => ?_).symm
  obtain ⟨P', hP⟩ := exists_frMap ψ P
  have hB := frBor_baseChange ψ h hP h₁
  obtain ⟨-, g1, g2, -⟩ := BorelGroupoid.frBor_groupoid E H Dw l Xo c S'
  have key : ∀ (w : Sp S' ⟶ X.Yo) (_ : X.pt P' = w) (hz : ⊤ ≤ (w ≫ X.inc) ⁻¹ᵁ X.F.U k),
      X.F.ChartFr k (w ≫ X.inc) hz Q → ψ (val s P) =
        (∏ ix, (t' * (fun i => Units.map (ψ : S →* S') (t i))⁻¹) ix ^ e ix).val * coef s k w hz := by
    rintro _ rfl hz hQ
    exact isVal_val s P S' ψ P' hP k hz Q _ hQ (g1 _ _ _ _ _ ht' (g2 _ _ _ hB))
  rw [map_mul, key _ (X.pt_frBor hB) hz hQ, ← _root_.mul_assoc]
  congr 1
  show (Units.map (ψ : S →* S') (∏ ix, t ix ^ e ix) * _).val = _
  rw [map_prod, ← Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl fun ix _ => by
    rw [map_zpow, Pi.mul_apply, Pi.inv_apply, ← mul_zpow, mul_comm (t' ix), mul_inv_cancel_left]
end GlobalTheory.FlagMod.FlagCover
