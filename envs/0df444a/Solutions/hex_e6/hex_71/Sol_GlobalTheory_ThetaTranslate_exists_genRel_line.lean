-- Prove2me | solution 1 for GlobalTheory.ThetaTranslate.exists_genRel_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T07:22:04.725055+00:00
-- url     : https://prove2.me/submissions/a4fcbf68-27bb-4c4f-a8f8-0d398fa60b9e

import Mathlib
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_e0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsCommonField
import Definitions.hex_94.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExpansionBijectiveOverFields
import Definitions.hex_c1.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstFamComponentsBasisExpansion
import Definitions.hex_40.hex_55.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorsionEqOneOfTranslationKeepsRatios
import Definitions.hex_75.hex_be.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsGenOfSection
import Definitions.hex_ed.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ToFSurjectiveFractionRing
import Theorems.hex_4b.hex_b9.Thm_P2M_GlobalTheory_ThetaTranslate_line__comp_5bf938907c36
import Theorems.hex_28.hex_d8.Thm_GlobalTheory_ArcTransport_genRel_val
import Theorems.hex_40.hex_8c.Thm_GlobalTheory_ConstFam_exists_gen_through
import Theorems.hex_7d.hex_6f.Thm_GlobalTheory_ConstFam_toStk_eq
import Theorems.hex_9a.hex_25.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TWM_exists_ratio
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff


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
  TopologicalSpace NumberField
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ThetaTranslate
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.FieldBaseChange GlobalTheory.ConstFam GlobalTheory.ThetaScalar
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H} {c : Coeff l}
  {O : Type} [CommRing O] {β : O →+* c.F} {k : Type} [Field k] {b : O →+* k} {a : ArcIn D l β k b}
  {P : DegData (PowerSeries k) (Ideal.span {PowerSeries.X})} [Module (𝓞 E) P.toPre.X]
  {oP : letI := H.starRing; P.toPre.OAct (𝓞 E)} {φ : P.toPre.P.A.left ⟶ a.D₀.P.A.left}
  {he : eSec P.toPre.P.A ≫ φ = spMap (PowerSeries.C (R := k)) ≫ eSec a.D₀.P.A}
  {w : LB.Iso P.toPre.P.L (a.D₀.P.L.pull φ)} {e : a.D₀.X ≃ₗ[𝓞 E] P.toPre.X} (hW : WitData a P oP φ he w e)
  {F : Type} [Field F] [Algebra (FractionRing (PowerSeries k)) F]
  {k₀ : Type} [Field k₀] [Algebra (FractionRing k) k₀] {f : k₀ →+* F}
  {m : TF (R := PowerSeries k) F ⟶ P.toPre.P.A} {m₀ : TF (R := k) k₀ ⟶ a.D₀.P.A}
  (hm : m.left ≫ φ = spMap f ≫ m₀.left)
include hW hm
namespace GlobalTheory.ThetaTranslate
theorem _root_.solution (j : ℕ) {v : LB.Gen (LB.LinComb P.toPre.P.L (DegPre.lineφ P.toPre F m) (DegPre.lineε j))}
    {v₀ : LB.Gen (LB.LinComb a.D₀.P.L (DegPre.lineφ a.D₀ k₀ m₀) (DegPre.lineε j))} (hv : v.IsGen) (hv₀ : v₀.IsGen) :
    ∃ κ : Fˣ, GenRel (F := F) w v (LB.pullGen _ _ _ v₀ (spMap f)) κ := by
  obtain ⟨v', hv', H⟩ := exists_gen_through hW.2.1 a.D₀.P.isLB P.toPre.P.isLB (lineφ_comp hW hm) v₀ hv₀
  obtain ⟨κ, hκ, hc⟩ := TWM.exists_ratio (F := F) P.toPre.P.isLB v hv v' hv' (fun _ _ _ => rfl)
  refine ⟨Units.mk0 κ hκ, (ArcTransport.genRel_val ((isGen_iff w).1 hW.2.1) a.D₀.P.isLB P.toPre.P.isLB hv
    (pullGen_isGen _ _ _ _ hv₀ _) _).2 ⟨lineφ_comp hW hm, fun y J₀ J hJ₀ hJ => ?_⟩⟩
  have e₁ : vS v y J = ArcTransport.unitStk y (Units.mk0 κ hκ) * vS v' y J :=
    Units.ext ((hc _ (𝟙 _) y J hJ).trans (congrArg (· * _) (toStk_eq y κ).symm))
  have e₂ := (val_pull hJ₀ v₀ (spMap f) (𝟙 _)).trans (H _ (𝟙 _) y J₀ J hJ₀ hJ)
  rw [e₁, mul_left_comm]
  exact congrArg _ e₂.symm
end GlobalTheory.ThetaTranslate
