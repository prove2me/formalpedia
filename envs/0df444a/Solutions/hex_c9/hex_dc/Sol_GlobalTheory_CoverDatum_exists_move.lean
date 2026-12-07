-- Prove2me | solution 1 for GlobalTheory.CoverDatum.exists_move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:18:27.263804+00:00
-- url     : https://prove2.me/submissions/417c2887-b59d-44c6-9e66-39c5810480fb

import Mathlib
import Definitions.hex_2a.hex_53.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsPsiTieOfValues
import Definitions.hex_33.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OmegaDataLevelForms
import Definitions.hex_f0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OscillatorModelValuesSixth
import Definitions.hex_72.hex_28.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsSimInducing
import Definitions.hex_15.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCoversOfHalves
import Definitions.hex_b2.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsometryInGam
import Theorems.hex_35.hex_84.Thm_GlobalTheory_CoverDatum_exists_isometry_inGam
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_83.hex_3e.Thm_Formalism_MainNotions_G_IsCs_three_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_3b.hex_67.Thm_GlobalTheory_AdjMove_redM_uMat_move
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_2b.hex_9d.Thm_GlobalTheory_ClassSumRule_exists_finite_of_isometry
import Theorems.hex_07.hex_1a.Thm_GlobalTheory_ClassSumRule_exists_root_value
import Theorems.hex_7d.hex_c0.Thm_GlobalTheory_ClassSumRule_latGHat_one_eq
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_5c.hex_f3.Thm_GlobalTheory_LevelQuotUnram_natCast_mem_Mb
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_67.hex_82.Thm_GlobalTheory_PinnedClassSum_exists_int_matrix
import Theorems.hex_8f.hex_d0.Thm_GlobalTheory_PinnedClassSum_exists_root_value
import Theorems.hex_25.hex_6b.Thm_GlobalTheory_PinnedClassSum_natCast_mem_Mb
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_c8.hex_bf.Thm_GlobalTheory_ThFr_IsSamePt_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_27.hex_c6.Thm_GlobalTheory_ZM_SegreCoord_bc
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CoverDatum
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism Formalism.IndefR Formalism.IndefR.FWT Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.Pj Formalism.IndefR.Datum
open scoped TensorProduct Matrix
open GlobalTheory.GeoLevel GlobalTheory.DatumInverseCharacter GlobalTheory.PinnedClassSum Formalism.L2.Host
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E} {Dw : Datum H}
set_option maxHeartbeats 1000000
namespace GlobalTheory.CoverDatum
theorem _root_.solution (S V : HSp D) (βS : GL (Fin S.rank) (EAf D)) (β : GL (Fin V.rank) (EAf D))
    {Λ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)} (hβ : IsSDFrame V β Λ 1) (e : AE D)
    {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {n : ℕ}
    (d : DeltaDat Xo c n) (io : Dw.La →ₗ[𝓞 D.host.E] (Fin V.rank → D.host.E))
    (hι : GlobalTheory.Member.IotaOK Dw V io) (hpq : 1 ≤ Dw.p + Dw.q) (hd : d.IsLev) (hA₂ : d.l₂.A = 1)
    (hint : ∀ x : Fin S.rank → Dw.La, IsIntM (uMat S V βS β e fun b => io (x b)))
    (xi : (Af D.host.F ⊗[D.host.F] D.host.E)ˣ →* ℂˣ) {χ : (AE D)ˣ →* Circle} {ξ : HChar D.host.E} (hχ : ChrEq χ ξ)
    (hxi : ∀ (g : GA D V) (x : (AE D)ˣ), IsDetRoot V g x →
      ((xi (Matrix.GeneralLinearGroup.det (finHom V g)) : ℂˣ) : ℂ) = ((χ x : Circle) : ℂ))
    (ht : ∀ P, ξ.TameAt P) (Q : Finset (Pl D.host.E)) (ch : ∀ P : Pl D.host.E, (kP P)ˣ →* ℂˣ)
    (hres : ∀ P ∈ Q, IsRes ξ P (ch P)) (hQ : ∀ P ∈ Q, d.I ≤ P.asIdeal)
    (hram : ∀ P, ¬ ξ.UnrAt P → P ∈ Q ∨ ∃ P' ∈ Q, Lev.IsConjPl P' P)
    (ψ : (LaI Xo c d ≃ₗ[𝓞 D.host.E] LaI Xo c d) →* c.Fˣ)
    (hψ : ∀ (k : LaI Xo c d ≃ₗ[𝓞 D.host.E] LaI Xo c d) (s : Sim Dw), s.InGam l d.l₂ →
      (∀ a, (Submodule.Quotient.mk (s.f d.l₂.M a) : LaI Xo c d) = k (Submodule.Quotient.mk a)) →
      ∀ u : GA D V, L2.Pj.gLat V u = latHat V → (∀ a, ∃ w ∈ latGHat V 1,
        (finHom V u).1.mulVec (finVec V (io a)) = finVec V (io (s.f d.l₂.M a)) + d.l₂.M • w) →
      (((ψ k : c.Fˣ) : c.F) : ℂ) = (xi (Matrix.GeneralLinearGroup.det (finHom V u)) : ℂˣ))
    (k : LaI Xo c d ≃ₗ[𝓞 D.host.E] LaI Xo c d) :
    ∃ (f : Dw.La →ₗ[𝓞 D.host.E] Dw.La) (y : ∀ P : Pl D.host.E, GL (Fin V.rank) (kP P)),
      (∀ x, (Submodule.Quotient.mk (f x) : LaI Xo c d) = k (Submodule.Quotient.mk x)) ∧
      (∀ x x', (d.pd : ℤ) ∣ Dw.EF (f x) (f x') - Dw.EF x x') ∧
      (∀ P ∈ Q, ∀ x : Fin S.rank → Dw.La, redM P (uMat S V βS β e fun b => io (x b)) =
        redM P (uMat S V βS β e fun b => io (f (x b))) * (y P).val) ∧
      (((ψ k : c.Fˣ) : c.F) : ℂ) = ∏ P ∈ Q, ((ch P (Matrix.GeneralLinearGroup.det (y P)) : ℂˣ) : ℂ) := by
  obtain ⟨s, hν, hs, hk⟩ := exists_isometry_inGam d hd hA₂ hpq k
  have hM₂ : 0 < d.l₂.M := by have := d.l₂.three_le; omega
  have hQ' : ∀ P ∈ Q, d.l₂.Mb ≤ P.asIdeal := fun P hP => (hd.2.2.2.1.le.trans Ideal.mul_le_right).trans (hQ P hP)
  obtain ⟨u, hu₀, hu, hus⟩ := GlobalTheory.ClassSumRule.exists_finite_of_isometry hι s hν
  obtain ⟨y, hy, hdet⟩ := exists_int_matrix hβ hu
  refine ⟨s.f d.l₂.M, fun P => Formalism.UG.bc (resS D.host.F P) y, hk, fun x x' => ?_, fun P hP x => ?_, ?_⟩
  · have := s.mult _ hM₂ x x'
    rw [hν, one_mul] at this
    exact (Int.natCast_dvd_natCast.2 (Dvd.intro_left _ hd.2.1.symm)).trans this
  · exact GlobalTheory.AdjMove.redM_uMat_move D S V βS β e _ io hint u y hy d.l₂.M P (hQ' P hP (natCast_mem_Mb d.l₂)) _ x fun b => by
      rw [← GlobalTheory.ClassSumRule.latGHat_one_eq hι.emb]
      exact hus _ hM₂ _
  · have hres' : ∀ P : Q, ((Matrix.GeneralLinearGroup.det (Formalism.UG.bc (resS D.host.F P.1) y) : (kP P.1)ˣ) : kP P.1) =
        resS D.host.F P.1 y.1.det := fun P => ((resS D.host.F P.1).map_det _).symm
    obtain ⟨z, hz, hval⟩ := exists_root_value d.l₂ hu₀ hχ ht Q ch hres hQ' hram _ hdet _ hres'
    rw [hψ k s hs hk u hu (hus _ hM₂), hxi u z hz, hval, ← Finset.prod_coe_sort Q]
end GlobalTheory.CoverDatum
