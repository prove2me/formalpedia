-- Prove2me | solution 1 for GlobalTheory.PowActProbe.premises_met
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:29:29.848718+00:00
-- url     : https://prove2.me/submissions/4e86d362-37d0-441d-9060-9df2d748dc51

import Mathlib
import Definitions.hex_f6.hex_82.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GPowPf
import Definitions.hex_30.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BoxRosati
import Definitions.hex_c7.hex_43.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PowOActOfGlobalFns
import Definitions.hex_58.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_PsiInOfComponent
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_33.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PowerSeriesDvrAdmissibleXIdeal
import Definitions.hex_1a.hex_2b.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_ExistsPowWithAction
import Theorems.hex_a9.hex_9c.Thm_GlobalTheory_ConstantFamily_cDvr_powerSeries
import Theorems.hex_2d.hex_67.Thm_GlobalTheory_ConstantFamily_powerSeries_dvr_admissible_X_ideal
import Theorems.hex_26.hex_f0.Thm_GlobalTheory_LN_GenericPoint_polAt_of_lift
import Theorems.hex_ed.hex_7a.Thm_GlobalTheory_LN_exists_polAV_of_polAt
import Theorems.hex_8e.hex_54.Thm_GlobalTheory_ObjMaps_exists_sab_id
import Theorems.hex_78.hex_13.Thm_GlobalTheory_PowActProbe_exists_pow
import Theorems.hex_84.hex_86.Thm_GlobalTheory_T_all_six_abelian_scheme_laws_hold
import Theorems.hex_c4.hex_df.Thm_GlobalTheory_T_exists_complex_cm_abelian_object
import Theorems.hex_11.hex_3e.Thm_GlobalTheory_ThetaDvr_thetaNZ_of_polAt
import Theorems.hex_b9.hex_ab.Thm_GlobalTheory_UU_exists_pelUnif_of_cdvr_unconditional
import Theorems.hex_2a.hex_4f.Thm_GlobalTheory_ZJ_isGt_splitExtOfAbelian
import Theorems.hex_19.hex_6c.Thm_GlobalTheory_exists_level_goodAt_all_primes_and_idx
import Theorems.hex_b7.hex_da.Thm_GlobalTheory_isAbelianScheme_pullback_obj
import Theorems.hex_1d.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sabPull
import Theorems.hex_75.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_H1_dim_unique
import Theorems.hex_90.hex_30.Thm_ReciprocityTheory_ChartRestriction_G_Out_CubePf_cubePull
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false

section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
namespace GlobalTheory.ConstantFamily
theorem exists_pelUnif_powerSeries :
    ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H), 1 ≤ D.p + D.q → ∃ (t : SAB H (Sp (PowerSeries ℂ))) (P : PELUnif (IsLocalRing.maximalIdeal (PowerSeries ℂ)) t), P.TorsionIso ∧ P.A.g = Module.finrank ℚ E / 2 * (D.p + D.q) ∧ 0 < P.A.g ∧ GlobalTheory.LN.CDvr (PowerSeries ℂ) ∧ GlobalTheory.LN.PolAt t (Out.jK (PowerSeries ℂ)) ∧ GlobalTheory.LN.SplitOver t.G (IsLocalRing.maximalIdeal _) ∧ GlobalTheory.LN.ThetaNZ t.G t.PP.L ∧ GlobalTheory.LN.admitted (PowerSeries ℂ) (IsLocalRing.maximalIdeal _) := by
  intro E _ _ _ H D hD
  obtain ⟨h₁, h₂, -⟩ := GlobalTheory.T.all_six_abelian_scheme_laws_hold
  obtain ⟨l, -⟩ := GlobalTheory.exists_level_goodAt_all_primes_and_idx E H 1 one_pos
  obtain ⟨b, o, -, -, hd, -⟩ := GlobalTheory.T.exists_complex_cm_abelian_object E H D hD l
  let f : Sp (PowerSeries ℂ) ⟶ Sp ℂ := spMap (PowerSeries.C (R := ℂ))
  obtain ⟨t, ⟨m⟩⟩ : ∃ t : SAB H (Sp (PowerSeries ℂ)), Nonempty (SABMap t o.t f) := by
    obtain ⟨_, _, _, _, _, m, -⟩ := sabPull Out.CubePf.cubePull f o.t
    exact ⟨_, ⟨m⟩⟩
  obtain ⟨m', -⟩ := ObjMaps.exists_sab_id o.t
  have hpol : GlobalTheory.LN.PolAt t (Out.jK (PowerSeries ℂ)) :=
    GlobalTheory.LN.GenericPoint.polAt_of_lift m m' o.proper o.ample o.ktriv _ (Out.jK (PowerSeries ℂ) ≫ f) (Category.comp_id _)
  have hp : IsProper t.G.hom := MorphismProperty.of_isPullback (P := @IsProper) m.cart.1 o.proper
  have hab : IsAbelianScheme t.G := ⟨t.semi.comm, t.semi.smooth, hp, t.semi.geomConnected⟩
  have hs : GlobalTheory.LN.SplitOver t.G (IsLocalRing.maximalIdeal _) :=
    ⟨_, ZJ.isGt_splitExtOfAbelian _ (isAbelianScheme_pullback_obj _ t.G hab)⟩
  obtain ⟨A, -, gen, hgen, hL, -⟩ := GlobalTheory.LN.exists_polAV_of_polAt h₁ h₂ E H _ t hpol
  obtain ⟨P, hPA, -, hP⟩ := GlobalTheory.UU.exists_pelUnif_of_cdvr_unconditional E H _ cDvr_powerSeries t A gen hgen hL hs
  have hst := smoothOfRelativeDimension_isStableUnderBaseChange.{0} (Module.finrank ℚ E / 2 * (D.p + D.q))
  have hdt : SmoothOfRelativeDimension (Module.finrank ℚ E / 2 * (D.p + D.q)) t.G.hom :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension _) m.cart.1 hd
  have hdA : SmoothOfRelativeDimension (Module.finrank ℚ E / 2 * (D.p + D.q)) A.A.hom := by
    have : SmoothOfRelativeDimension (Module.finrank ℚ E / 2 * (D.p + D.q))
        ((Over.pullback (Out.jK (PowerSeries ℂ))).obj t.G).hom :=
      hst.of_isPullback (IsPullback.of_hasPullback t.G.hom (Out.jK (PowerSeries ℂ))) hdt
    have hi : IsIso gen.inv.left := inferInstanceAs (IsIso ((Over.forget _).map gen.inv))
    exact hst.of_isPullback (IsPullback.of_horiz_isIso (fst := gen.inv.left) (g := 𝟙 _)
      ⟨(Over.w gen.inv).trans (Category.comp_id _).symm⟩) this
  have hg : P.A.g = Module.finrank ℚ E / 2 * (D.p + D.q) := by
    rw [hPA]
    exact H1.dim_unique _ A.smoothDim hdA (eSec A.A (IsLocalRing.closedPoint _))
  have h2 : 2 ≤ Module.finrank ℚ E := by
    rw [← Module.finrank_mul_finrank ℚ (maximalRealSubfield E) E, Algebra.IsQuadraticExtension.finrank_eq_two _ E]
    have := Module.finrank_pos (R := ℚ) (M := maximalRealSubfield E)
    omega
  refine ⟨t, P, hP, hg, ?_, cDvr_powerSeries, hpol, hs,
    GlobalTheory.ThetaDvr.thetaNZ_of_polAt h₁ h₂ E H _ t hpol, powerSeries_dvr_admissible_X_ideal⟩
  rw [hg]
  exact Nat.mul_pos (by omega) hD
end GlobalTheory.ConstantFamily
end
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.MainNotions.ModuliIntegralCharts.H1
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PowActProbe
theorem solution (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Δ : Datum H)
    (h : 1 ≤ Δ.p + Δ.q) (n : ℕ) :
    ∃ (t : SAB H (Sp (PowerSeries ℂ))) (P : PELUnif (maximalIdeal (PowerSeries ℂ)) t), 0 < P.A.g ∧
      ∃ D' : DegData (PowerSeries ℂ) (maximalIdeal _), Nonempty (IsPowDeg D'.toPre P.D.toPre n) := by
  obtain ⟨t, P, -, -, hg, -⟩ := GlobalTheory.ConstantFamily.exists_pelUnif_powerSeries E H Δ h
  exact ⟨t, P, hg, exists_pow _ _ P.D n⟩
