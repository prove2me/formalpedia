-- Prove2me | solution 1 for GlobalTheory.CoordSep.exists_isThetaFam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T12:19:47.026253+00:00
-- url     : https://prove2.me/submissions/2f741d00-9df4-455f-a248-5ebaf1941a44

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
import Theorems.hex_ef.hex_fe.Thm_GlobalTheory_AbLaw_CubeAssembly_cube_gen
import Theorems.hex_c9.hex_7c.Thm_GlobalTheory_AbSquare_square_of_cube
import Theorems.hex_d5.hex_a4.Thm_GlobalTheory_AmpleLocal_Sc_pow
import Theorems.hex_de.hex_32.Thm_GlobalTheory_Ex_Roots_pow
import Theorems.hex_49.hex_74.Thm_GlobalTheory_GlobalLift_exists_section
import Theorems.hex_21.hex_c1.Thm_GlobalTheory_GlobalLift_exists_symLift_pull
import Theorems.hex_ca.hex_b9.Thm_GlobalTheory_HasQExpansion_pow
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_f8.hex_51.Thm_GlobalTheory_ThetaPtExist_exists_generator_of_isField
import Theorems.hex_25.hex_fc.Thm_GlobalTheory_ThetaPtExist_exists_isGenSec_of_retract
import Theorems.hex_e5.hex_04.Thm_GlobalTheory_ThetaPtExist_exists_isTwistPull
import Theorems.hex_d3.hex_0b.Thm_GlobalTheory_VVRank_exists_gen_pullTo
import Theorems.hex_b2.hex_a4.Thm_GlobalTheory_VVRank_exists_isTwistPull
import Theorems.hex_a2.hex_7d.Thm_GlobalTheory_exists_gen_negLB
import Theorems.hex_f6.hex_eb.Thm_GlobalTheory_kerPow_of_square
import Theorems.hex_23.hex_a6.Thm_GlobalTheory_secM_invariant_eq_bot_or_univ_at_geometric_point
import Theorems.hex_67.hex_8d.Thm_GlobalTheory_symLift_odd
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
theorem _root_.solution {k : ℕ} (hk : Odd k) {I : Type} (x : I → (Over.mk s ⟶ P.A)) (hx : ∀ i, x i ^ k ^ 2 = 1) :
    ∃ t, IsThetaFam P k ((k : ℤ) ^ 2) x t := by
  have hL := P.isLB
  let T : Over S := Over.mk s
  let e := (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv.symm
  haveI : Subsingleton T.left := inferInstanceAs (Subsingleton (PrimeSpectrum K))
  obtain ⟨p⟩ : Nonempty T.left := inferInstanceAs (Nonempty (PrimeSpectrum K))
  obtain ⟨t, -, ht⟩ : ∃ t : SecM P.A P.L 1 T, t ≠ 0 ∧ ∀ s, ∃ r : Γ(T.left, ⊤), r • t = s :=
    ThetaPtExist.exists_generator_of_isField (MulEquiv.isField (Field.toIsField K) e.symm.toMulEquiv)
      (((secM_invariant_eq_bot_or_univ_at_geometric_point hLaw.polBaseChange).1 hLaw.globalSectionsRank S P K s 1 le_rfl).trans (one_pow _))
  obtain ⟨th, hth⟩ := ThetaPtExist.exists_isGenSec_of_retract hL (𝟙 T) (𝟙 T) (Category.comp_id _) t ht
  obtain ⟨α₀, hα₀⟩ := hLaw.mulPull _ P k
  obtain ⟨α, hα, -⟩ := exists_gen_pullTo (φ' := ![(snd T P.A).left, (snd T P.A ^ k).left]) α₀ hα₀ (snd T P.A).left
    (fun i => by
      fin_cases i
      · exact Category.comp_id _
      · change (snd T P.A).left ≫ (mulA P.A k).left = (snd T P.A ^ k).left
        rw [← Over.comp_left, MonObj.comp_pow, Category.comp_id])
  obtain ⟨s₁, hs₁⟩ := ThetaPtExist.exists_isTwistPull hL (mulT P.A T k) (snd T P.A ^ k) (lift_snd _ _)
    ((k : ℤ) ^ 2) 1 α hα th
  have sym := (symLift_odd hLaw.globalFns
    (kerPow_of_square (AbSquare.square_of_cube AbLaw.CubeAssembly.cube_gen).1).2.2 (exists_gen_negLB hLaw.globalFns)).1
  have hU : ∀ i, ∃ θ : ThetaGrp P.A P.L ((k : ℤ) ^ 2) T, SymLift P.A P.L ((k : ℤ) ^ 2) (k ^ 2) (x i) θ := fun i => by
    obtain ⟨V, hV, θ, hθ⟩ := (sym S P (k ^ 2) hk.pow T (x i) (hx i)).1 p
    obtain ⟨h, hh⟩ := exists_section hV
    obtain ⟨θ', hθ'⟩ := exists_symLift_pull hL h hθ
    rw [← Category.assoc, hh, Category.id_comp] at hθ'
    rw [← Nat.cast_pow]
    exact ⟨θ', hθ'⟩
  choose U hU using hU
  choose s₂ hs₂ using fun i => ThetaPtExist.exists_isTwistPull hL (translT P.A (U i).pt) (translPt P.A (U i).pt)
    (lift_snd _ _) ((k : ℤ) ^ 2) ((k : ℤ) ^ 2) (U i).φ (U i).isGen s₁
  exact ⟨s₂, th, s₁, α, U, hth, hα, hs₁, hU, hs₂⟩
end GlobalTheory.CoordSep
