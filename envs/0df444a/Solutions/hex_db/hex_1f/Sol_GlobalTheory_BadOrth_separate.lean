-- Prove2me | solution 1 for GlobalTheory.BadOrth.separate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T13:58:15.317479+00:00
-- url     : https://prove2.me/submissions/3353c20d-ad41-4677-b3d4-0eaba7a6ad53

import Mathlib
import Definitions.hex_ef.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LengthPosOfPosDef
import Definitions.hex_b1.hex_75.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdjFormula
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_09.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaPairingInvariant
import Definitions.hex_82.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DatP
import Definitions.hex_81.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchrodingerIntertwinerSchwartzBruhatIsTheta
import Definitions.hex_f7.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOrEqOfPlaceIdem
import Definitions.hex_1e.hex_28.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_SqNormIntegralFundamentalDomainEqL2NormSq
import Definitions.hex_75.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_AddNsmulResidueAssoc
import Definitions.hex_af.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SelfDualLatticePairingDual
import Definitions.hex_56.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchrodingerImagesOrthogonalDisjointSplitSupport
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_09.hex_b1.Thm_Formalism_L2_Theta_cA_cA
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_a2.hex_9c.Thm_GlobalTheory_DualPairCheck_cA_cA
import Theorems.hex_ef.hex_ac.Thm_GlobalTheory_Grow_IsQuotIntL1_conj
import Theorems.hex_3a.hex_81.Thm_GlobalTheory_Grow_RapidDec_conj
import Theorems.hex_ec.hex_2a.Thm_GlobalTheory_LatVac_cA_cA
import Theorems.hex_c5.hex_be.Thm_GlobalTheory_LatVac_latO_selfDual_approx_sign
import Theorems.hex_e6.hex_1a.Thm_GlobalTheory_OrientedHeis_symplO_skew
import Theorems.hex_d8.hex_24.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_conj
import Theorems.hex_93.hex_27.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_infPart_half
import Theorems.hex_36.hex_de.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_mem_of_dual
import Theorems.hex_fb.hex_f7.Thm_GlobalTheory_PlaceModelSum_isSplitIdem_cA
import Theorems.hex_4d.hex_60.Thm_GlobalTheory_PlaceModel_infPart_half
import Theorems.hex_89.hex_9e.Thm_GlobalTheory_PlaceModel_isHalf_iff
import Theorems.hex_ef.hex_f5.Thm_GlobalTheory_PlaceModel_mem_half
import Theorems.hex_d6.hex_25.Thm_GlobalTheory_PlaceModel_mem_of_dual
import Theorems.hex_60.hex_d2.Thm_GlobalTheory_PlaceModel_symplO_skew
import Theorems.hex_7b.hex_6d.Thm_GlobalTheory_PlaceModel_symplO_smul
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_a6.hex_d2.Thm_GlobalTheory_SplitScalar_isHalf_iff
import Theorems.hex_6e.hex_ec.Thm_GlobalTheory_SplitScalar_symplO_skew
import Theorems.hex_24.hex_75.Thm_GlobalTheory_SplitScalar_symplO_smul
import Theorems.hex_a3.hex_3e.Thm_GlobalTheory_WeilVacMove_symplO_skew
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RawLift
open GlobalTheory.BadPlace
open Classical
noncomputable section
open GlobalTheory GlobalTheory.BadOrth
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
namespace GlobalTheory.BadOrth
theorem _root_.solution : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)) (ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)), IsStdChar D ψ (-1) → IsSelfDualC S ΛS → IsSelfDualC T ΛT → ∀ e : AE D, IsSplitIdem D e → ∀ k : ℕ, 0 < k → ∀ x : WO S T, IsHalf (cA D e) x → (∀ u ∈ (latO S T (ΛS : Set (Fin S.rank → D.host.E)) (ΛT : Set (Fin T.rank → D.host.E)) fun _ => True), IsHalf (cA D e) u → x ≠ k • u) → ∃ y : WO S T, IsHalf e y ∧ (∀ u ∈ (latO S T (ΛS : Set (Fin S.rank → D.host.E)) (ΛT : Set (Fin T.rank → D.host.E)) fun _ => True), ψ (symplO S T (k • u) y) = 1) ∧ ψ (symplO S T x y) ≠ 1 := by
  intro D ψ S T ΛS ΛT hψ hS hT e he k hk x hx hxL
  have hdual := (GlobalTheory.LatVac.latO_selfDual_approx_sign D ψ S T _ _ hψ hS hT).1
  have half' : ∀ {a : AE D} {u : WO S T}, IsHalf a u ↔ a • u = u := fun {a u} =>
    (PlaceModel.isHalf_iff S T).trans (PlaceModel.mem_half S T)
  have hce : PlaceModelSum.IsOrthSum (cA D e) :=
    ⟨Unit, {()}, fun _ => cA D e, fun _ _ => PlaceModelSum.isSplitIdem_cA he,
      fun i _ j _ h => absurd (Subsingleton.elim j i) h, by rw [Finset.sum_singleton]⟩

  let r : AE D := algebraMap D.host.F (AE D) ((k : D.host.F)⁻¹)
  have hrk : r * (k : AE D) = 1 := by
    rw [← map_natCast (algebraMap D.host.F (AE D)) k, ← map_mul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 hk.ne'), map_one]
  have hcr : cA D r = r := by
    have h1 : cA D r * (k : AE D) = 1 := by rw [← map_natCast (cA D) k, ← map_mul, hrk, map_one]
    calc cA D r = cA D r * ((k : AE D) * r) := by rw [mul_comm (k : AE D) r, hrk, mul_one]
      _ = r := by rw [← mul_assoc, h1, one_mul]
  have hnat : ∀ z : WO S T, k • z = (k : AE D) • z := fun z => (Nat.cast_smul_eq_nsmul (AE D) k z).symm
  have hrkz : ∀ z : WO S T, r • (k • z) = z := fun z => by rw [hnat, smul_smul, hrk, one_smul]
  have hkrz : ∀ z : WO S T, k • (r • z) = z := fun z => by rw [hnat, smul_smul, mul_comm, hrk, one_smul]

  have hΛΛ : ∀ y ∈ (latO S T (ΛS : Set (Fin S.rank → D.host.E)) (ΛT : Set (Fin T.rank → D.host.E)) fun _ => True), IsHalf e y → ∀ u ∈ (latO S T (ΛS : Set (Fin S.rank → D.host.E)) (ΛT : Set (Fin T.rank → D.host.E)) fun _ => True), ψ (symplO S T u y) = 1 := by
    intro y hy hye u hu
    have hinf : y.map (infPart D) = 0 := by
      refine hce.conj.infPart_half ((PlaceModel.isHalf_iff S T).1 ?_)
      rw [cA_cA]; exact hye
    rw [PlaceModel.symplO_skew, AddChar.map_neg_eq_inv, (hdual y hinf).1 hy u hu, inv_one]
  by_contra hno
  push_neg at hno
  have hrx : IsHalf (cA D e) (r • x) := half'.2 (by rw [smul_comm, half'.1 hx])
  have hmem := hce.mem_of_dual hdual (r • x) ((PlaceModel.isHalf_iff S T).1 hrx) (fun y hy => by
    obtain ⟨hy1, hy2⟩ := AddSubgroup.mem_inf.1 hy
    have hye : IsHalf e y := by
      have := (PlaceModel.isHalf_iff S T).2 hy2
      rwa [cA_cA] at this
    have hrye : IsHalf e (r • y) := half'.2 (by rw [smul_comm, half'.1 hye])
    have h1 := hno (r • y) hrye (fun u hu => by
      rw [← hcr, ← PlaceModel.symplO_smul S T, hrkz]
      exact hΛΛ y hy1 hye u hu)
    rwa [PlaceModel.symplO_smul S T, hcr])
  obtain ⟨h1, h2⟩ := AddSubgroup.mem_inf.1 hmem
  exact hxL (r • x) h1 ((PlaceModel.isHalf_iff S T).2 h2) (hkrz x).symm
end GlobalTheory.BadOrth
