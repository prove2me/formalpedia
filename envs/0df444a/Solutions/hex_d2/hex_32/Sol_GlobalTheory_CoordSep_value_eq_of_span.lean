-- Prove2me | solution 1 for GlobalTheory.CoordSep.value_eq_of_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T09:51:44.034775+00:00
-- url     : https://prove2.me/submissions/acafccaf-64c6-4a7a-b28c-0ffe0a8621a2

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_38.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsThetaPtOverOfSubsingleton
import Definitions.hex_56.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfMemChart
import Definitions.hex_90.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LocGenOfTrivial
import Definitions.hex_b7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecMInvariantEqBotOrUnivAtGeometricPoint
import Definitions.hex_7e.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsSecValueIsUnit
import Definitions.hex_8f.hex_43.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfAssociated
import Definitions.hex_cb.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeTheoremAndSectionsFiniteGrowthAbelianVariety
import Definitions.hex_a8.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaCoordinatesExistUniqueSeparatePoints
import Theorems.hex_ba.hex_36.Thm_GlobalTheory_CoordSep_sv_value
import Theorems.hex_3f.hex_b5.Thm_GlobalTheory_CoordSep_rel_of_mem_span
import Theorems.hex_37.hex_ba.Thm_GlobalTheory_ThetaCoord_sv_of_isValueAt
import Theorems.hex_fd.hex_73.Thm_GlobalTheory_VVRank_sv_pullS
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
open GlobalTheory GlobalTheory.CoordSep
open GlobalTheory.ThetaCoord GlobalTheory.CommPairing GlobalTheory.GlobalLift GlobalTheory.VVRank
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] {L : LB A.left} {T : Over S} {k : ℤ}
namespace GlobalTheory.CoordSep
theorem _root_.solution (hL : L.IsLB) {I : Type} {t : I → LB.Sec (LPow A L k T)} {z z' : T ⟶ A} {τ : Frame L k z}
    {τ' : Frame L k z'} {v : I → Γ(T.left, ⊤)} (hv : ∀ i, IsValueAt A L k (t i) z τ (v i))
    (hv' : ∀ i, IsValueAt A L k (t i) z' τ' (v i)) {T' : Over S} (h : T' ⟶ T)
    (H : Submodule.span Γ(T'.left, ⊤) (Set.range fun i => pullM A L k h (SecM.ofSec A (t i))) = ⊤)
    {σ : Frame L k (h ≫ z)} {σ' : Frame L k (h ≫ z')}
    (hσ : ∀ y J, Good L y J → val σ (𝟙 T'.left) y J = val τ h.left y J)
    (hσ' : ∀ y J, Good L y J → val σ' (𝟙 T'.left) y J = val τ' h.left y J)
    {w : LB.Sec (LPow A L k T')} {a a' : Γ(T'.left, ⊤)} (ha : IsValueAt A L k w (h ≫ z) σ a)
    (ha' : IsValueAt A L k w (h ≫ z') σ' a') : a = a' := fn_ext fun y _ => by
  choose J hJ using fun χ : T'.left ⟶ A.left => exists_chart hL (χ y)
  replace hJ : Good L y J := hJ
  have e : ∀ (i) {z : T ⟶ A} {τ : Frame L k z}, IsValueAt A L k (t i) z τ (v i) →
      ThetaAct.sv (pullM A L k h (SecM.ofSec A (t i))) (lift (𝟙 T') (h ≫ z)).left y J =
        gs h.left y ⊤ (v i) * (val τ h.left y J).val := fun i z τ hv => by
    refine (sv_pullS A k h (t i) _ y hJ).trans ?_
    rw [← Over.comp_left, lift_whiskerRight, Category.id_comp]
    exact sv_of_isValueAt hv h hJ
  have q : sv A w (lift (𝟙 T') (h ≫ z)).left y J * (val τ' h.left y J).val =
      sv A w (lift (𝟙 T') (h ≫ z')).left y J * (val τ h.left y J).val :=
    rel_of_mem_span hJ (fun i => by rw [e i (hv i), e i (hv' i), mul_right_comm]) (w := SecM.ofSec A w)
      (H.ge trivial)
  rw [sv_value ha hJ, sv_value ha' hJ, hσ y J hJ, hσ' y J hJ, mul_right_comm] at q
  exact (Units.mul_left_inj _).1 ((Units.mul_left_inj _).1 q)
end GlobalTheory.CoordSep
