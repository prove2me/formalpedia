-- Prove2me | solution 1 for GlobalTheory.ZH.WeightBound.nuGe_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T09:23:17.118523+00:00
-- url     : https://prove2.me/submissions/301beb78-1a5e-4b7b-9b30-e5e123577de9

import Mathlib
import Definitions.hex_1a.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TWMain
import Definitions.hex_fa.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SemistableReduction__SemistableReductionSt_184d2c70c106979e
import Definitions.hex_2d.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LawsThirdToSixthOfLaws
import Definitions.hex_93.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TwistedPrincipalPolarisationSectionsBaseChange
import Definitions.hex_9d.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ValuationThetaRatioEqBilinear
import Definitions.hex_76.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBasisOfCoord
import Definitions.hex_a2.hex_25.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValueAtOrigin
import Definitions.hex_12.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsPrimGenerator
import Definitions.hex_f2.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValueAtFormalTorsion
import Definitions.hex_33.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TestQuadraticFormEqPsiValuationMul
import Definitions.hex_d9.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGlobalGenerators
import Definitions.hex_21.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaSysFFMemFinitePerpProj
import Definitions.hex_0c.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTorusPoint
import Definitions.hex_2d.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsRatLog
import Definitions.hex_e2.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UtestGeomNonempty
import Definitions.hex_e5.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsExpandsFAndNuGeOfIsComb
import Definitions.hex_87.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LinCombValueAct
import Definitions.hex_3d.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NuGeTranslatePullSmul
import Definitions.hex_7c.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsEquivYEqZero
import Definitions.hex_7e.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_EigensectionSupport
import Definitions.hex_b7.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_EqZeroOfSumV
import Definitions.hex_4e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NormVal
import Definitions.hex_ec.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_WeightSpaceValuesIntegralTorsionBoundShortestVec
import Theorems.hex_de.hex_6e.Thm_GlobalTheory_ZH_WeightBound_isComb_iff
import Theorems.hex_b7.hex_66.Thm_GlobalTheory_ZH_WeightBound_pt_pow
import Theorems.hex_13.hex_20.Thm_GlobalTheory_ZH_WeightBound_isUnit_level
import Theorems.hex_70.hex_71.Thm_GlobalTheory_ZH_WeightBound_val_nonneg
import Theorems.hex_d5.hex_a4.Thm_GlobalTheory_AmpleLocal_Sc_pow
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_c1.hex_32.Thm_GlobalTheory_IsGenerated_pow_add
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_73.hex_dc.Thm_GlobalTheory_MulSplit_IsG_pow
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_11.hex_75.Thm_GlobalTheory_PairingLevels_Rep_pow
import Theorems.hex_c7.hex_97.Thm_GlobalTheory_SymFrame_HasGen_inv
import Theorems.hex_8b.hex_48.Thm_GlobalTheory_TwistZero_Triv_inv
import Theorems.hex_a2.hex_5e.Thm_GlobalTheory_UT_CoefVal_HV_pow
import Theorems.hex_9e.hex_35.Thm_GlobalTheory_UT_PhiOrder_Rep_inv
import Theorems.hex_29.hex_86.Thm_GlobalTheory_UT_PhiOrder_Rep_pow
import Theorems.hex_7d.hex_b1.Thm_GlobalTheory_UT_SymFrame_GRep_inv
import Theorems.hex_02.hex_ef.Thm_GlobalTheory_UT_SymFrame_GRep_pow
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_ef.hex_56.Thm_GlobalTheory_ZH_SecComb_lin_comb_value_act
import Theorems.hex_ab.hex_68.Thm_GlobalTheory_ZH_SecValue_isComb_iff
import Theorems.hex_b9.hex_d1.Thm_GlobalTheory_ZH_exists_expandsF_and_nuGe_of_isComb
import Theorems.hex_22.hex_cb.Thm_GlobalTheory_ZH_nuGe_translate_pull_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.ZH
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.WeightBound
open Classical GlobalTheory.ZH.GlobalGen
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω} {ρ : S.Real} {p : ℕ} [Fact p.Prime]
  {y₀ : S.R →+* PadicAlgCl p} {u : ρ.UTest p y₀}
variable (hLL : LL) (hT : TwistBCSpanStatement) (hVR : TWM.VRatioGtStatement) (hTW : TWStatement) (hUU : UUStatement)
  [CharZero u.V] {ϖ : u.V} (hϖ : Irreducible ϖ) {Q : u.D.toPre.X → ℤ} (hQ : QForm.IsQ u.D.toPre ϖ Q)
  {v : AddValuation (PadicAlgCl p) (WithTop ℚ)} (hv : ValOver ϖ (PadicAlgCl p) v) {π : PadicAlgCl p} (hnv : NormVal π v)
  (Φ : u.Geom) {w₀ : W0 u.U.toUnifPre} (hw₀ : NormW u.U.toUnifPre w₀ Φ.rig)
  {th₀ : SecA u.A (PadicAlgCl p) 1} {ϑ : Fam u.D.toPre (PadicAlgCl p) 1} (hexp : u.U.ExpandsF (PadicAlgCl p) 1 w₀ th₀ ϑ) (hprim : Prim u.D Q v ϑ)
  {c : PadicAlgCl p}
  (hc : ∀ j, Φ.th.f j = liftFun u.A.A _ ((Scheme.ΓSpecIso (CommRingCat.of (PadicAlgCl p))).inv.hom c) * th₀.f j)
  (hint : ∀ a : o, ‖y₀ (algebraMap o S.R a)‖ ≤ 1)
include hLL hT hVR hTW hUU hϖ hQ hv hnv hw₀ hexp hprim hc hint
namespace GlobalTheory.ZH.WeightBound
theorem _root_.solution (r : ℚ) (hrc : (r : WithTop ℚ) ≤ v c) (j : S.J) (σ : Fam u.D.toPre (PadicAlgCl p) S.N)
    (hσ : u.U.ExpandsF (PadicAlgCl p) S.N w₀ (Φ.s j) σ) : NuGe u.D Q (PadicAlgCl p) v S.N σ r := by
  have hN : 2 ≤ S.N := S.N_ge
  have hr : 1 ≤ S.r := S.r_pos
  have hk : 2 ≤ S.r * S.N := by nlinarith
  have hodd : Odd (ρ.n ^ ρ.k) := ρ.n_odd.pow
  have hd : ρ.n ^ ρ.k ∣ S.r * S.N := Dvd.dvd.mul_left (by rw [ρ.N_eq]; exact dvd_pow_self _ two_ne_zero) _
  have hmun : IsUnit ((ρ.n ^ ρ.k : ℕ) : u.V) := isUnit_of_dvd_unit (Nat.cast_dvd_cast hd) (isUnit_level u hint)
  obtain ⟨-, hlin⟩ := GlobalTheory.ZH.SecComb.lin_comb_value_act u.V u.A (PadicAlgCl p) S.N
  obtain ⟨-, hnu⟩ := GlobalTheory.ZH.exists_expandsF_and_nuGe_of_isComb hLL u.V u.complete ϖ hϖ u.D Q hQ (PadicAlgCl p) v hv u.A u.G u.semi u.U w₀ hw₀.1
    S.N (by omega)
  obtain ⟨a, e, hae⟩ := ρ.orbit j
  obtain ⟨t, ht⟩ := (hlin S.J (fun l => y₀ (algebraMap o S.R (S.ρ a l ρ.i₀))) Φ.s).1
  have hz : S.ζ ^ (e * ((S.r * S.N) ^ 2 - 1)) * S.ζ ^ e = 1 := by
    rw [← pow_add, ← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (Nat.one_le_pow _ _ (by omega)), Nat.mul_comm,
      pow_mul, S.prim.pow_eq_one, one_pow]
  have hcomb : IsComb (fun _ : Unit => t) (fun _ => y₀ (algebraMap o S.R (S.ζ ^ (e * ((S.r * S.N) ^ 2 - 1))))) (Φ.s j) :=
    (isComb_iff _ _ _).2 fun m => by
      rw [Fintype.sum_unique, (isComb_iff _ _ _).1 ht m, Finset.sum_eq_single j, hae, if_pos rfl, ← _root_.mul_assoc,
        ← map_mul, ← map_mul, ← map_mul, hz, map_one, map_one, map_one, _root_.one_mul]
      · intro b _ hb
        rw [hae, if_neg hb, map_zero, map_zero, map_zero, zero_mul]
      · exact fun h => absurd (Finset.mem_univ _) h
  have := hnu Unit _ _ _ 0 r hcomb (fun _ => val_nonneg hnv hint _)
    (fun _ σ' hσ' => GlobalTheory.ZH.nuGe_translate_pull_smul hLL hT hVR hTW hUU u.V u.complete ϖ hϖ u.D Q hQ (PadicAlgCl p) v hv u.A u.G
      u.semi u.U w₀ Φ.rig hw₀ th₀ ϑ hexp hprim (ρ.n ^ ρ.k) S.N ρ.N_eq hodd hmun c r Φ.th hrc hc Φ.α Φ.α_gen Φ.α_norm
      (Φ.s ρ.i₀) t _ (Φ.U a) σ' Φ.s_zero (pt_pow Φ a) (Φ.U_sym a) ((Φ.U_act a _ t).2 ht) hσ') σ hσ
  rwa [add_zero] at this
end GlobalTheory.ZH.WeightBound
