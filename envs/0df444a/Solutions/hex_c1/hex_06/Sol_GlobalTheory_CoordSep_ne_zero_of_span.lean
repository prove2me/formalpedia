-- Prove2me | solution 1 for GlobalTheory.CoordSep.ne_zero_of_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T13:40:43.830575+00:00
-- url     : https://prove2.me/submissions/cb3e791e-d4b4-4472-a202-085f6793b9ef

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
import Theorems.hex_ef.hex_fe.Thm_GlobalTheory_AbLaw_CubeAssembly_cube_gen
import Theorems.hex_c9.hex_7c.Thm_GlobalTheory_AbSquare_square_of_cube
import Theorems.hex_35.hex_94.Thm_GlobalTheory_IsRatioFamily_gs_eq
import Theorems.hex_33.hex_fa.Thm_GlobalTheory_NoBasePoint_exists_sec_value_isUnit
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_fa.hex_9e.Thm_GlobalTheory_forall_geometricallyIntegral_of_smooth_of_geometricallyConnected
import Theorems.hex_23.hex_a6.Thm_GlobalTheory_secM_invariant_eq_bot_or_univ_at_geometric_point
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
variable {S : Scheme.{0}} (P : PolAV S) {T : Over S}
variable {P}
variable (hLaw : Laws) {K : Type} [Field K] [IsAlgClosed K] [IsLocallyNoetherian S] (s : Sp K ⟶ S)
include hLaw
namespace GlobalTheory.CoordSep
theorem _root_.solution {N : ℕ} (hN : 2 ≤ N) {I : Type} {t : I → LB.Sec (LPow P.A P.L N (Over.mk s))}
    (H : Submodule.span Γ((Over.mk s).left, ⊤) (Set.range fun i => SecM.ofSec P.A (t i)) = ⊤)
    {z : Over.mk s ⟶ P.A} {τ : Frame P.L N z} {v : I → Γ((Over.mk s).left, ⊤)}
    (hv : ∀ i, IsValueAt P.A P.L N (t i) z τ (v i)) : ¬ ∀ i, v i = 0 := fun h0 => by
  obtain ⟨w, τ', a, -, ha, hu⟩ := NoBasePoint.exists_sec_value_isUnit
    forall_geometricallyIntegral_of_smooth_of_geometricallyConnected
    (AbSquare.square_of_cube AbLaw.CubeAssembly.cube_gen).1
    ((secM_invariant_eq_bot_or_univ_at_geometric_point hLaw.polBaseChange).1 hLaw.globalSectionsRank) (fun S _ P n hn => let h := hLaw.mulN S P n hn;
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩) S P K s N hN z
  let y : (Over.mk s).left := IsLocalRing.closedPoint K
  choose J hJ using fun χ : (Over.mk s).left ⟶ P.A.left => exists_chart P.isLB (χ y)
  replace hJ : Good P.L y J := hJ
  have q := rel_of_mem_span (z := z) (z' := z) (a := 1) (b := 0) hJ
    (fun i => by
      rw [_root_.mul_one, mul_zero]
      refine (sv_value (hv i) hJ).trans ?_
      rw [h0, gs_eq _ _ ⊤ trivial, map_zero, map_zero, zero_mul]) (w := SecM.ofSec P.A w) (H.ge trivial)
  rw [_root_.mul_one, mul_zero] at q
  obtain ⟨u, rfl⟩ := hu
  have := (sv_value ha hJ).symm.trans q
  rw [gs_unit _ _ ⊤ trivial, ← Units.val_mul] at this
  exact Units.ne_zero _ this
end GlobalTheory.CoordSep
