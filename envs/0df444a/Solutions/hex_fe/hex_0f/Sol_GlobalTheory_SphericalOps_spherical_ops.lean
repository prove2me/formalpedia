-- Prove2me | solution 1 for GlobalTheory.SphericalOps.spherical_ops
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T09:11:21.618562+00:00
-- url     : https://prove2.me/submissions/de989ff7-9481-4a60-ab92-a71121b51b6c

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_6f.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffDerivSnoc
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_b2.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryTopology
import Definitions.hex_38.hex_98.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsDCOfMemDoubleCoset
import Definitions.hex_41.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAntiInvolutionOfChars
import Definitions.hex_88.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegrableOnFundamentalDomainMulRight
import Definitions.hex_f0.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotentsStatement
import Definitions.hex_0e.hex_36.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvolutionSphericalHeckeAntiStatement
import Definitions.hex_47.hex_34.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertPlaceHeckeDoubleCosetsInverseRepsLabelStatement
import Definitions.hex_9c.hex_52.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DivisorsAtInvDualLabelAndStabilizerMulStatement
import Definitions.hex_c8.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsHyperspecialDoubleCosetOfElementaryDivisorStatement
import Definitions.hex_c3.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ElementaryDivisorsInvHeckeElementSplitPlaceStatement
import Definitions.hex_fe.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IdemOfIsPrimeIdem
import Theorems.hex_6f.hex_58.Thm_GlobalTheory_SphericalOps_integral_adjoint
import Theorems.hex_4a.hex_1c.Thm_GlobalTheory_SphericalOps_isMultMap_heckeOn
import Theorems.hex_b4.hex_f9.Thm_GlobalTheory_SphericalOps_labelUnique
import Theorems.hex_79.hex_b1.Thm_GlobalTheory_SphericalOps_splitDict
import Theorems.hex_80.hex_70.Thm_GlobalTheory_SphericalOps_level_heckeLin
import Theorems.hex_21.hex_c5.Thm_GlobalTheory_SphericalOps_comm_heckeLin
import Theorems.hex_7f.hex_50.Thm_GlobalTheory_SphericalOps_exists_dual
import Theorems.hex_e9.hex_ff.Thm_Formalism_FrobeniusOrbits_Cond_aut
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_1c.hex_fe.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_Unfold_countableGamma
import Theorems.hex_3b.hex_13.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_Unfold_topGroupHA
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_07.hex_0b.Thm_GlobalTheory_AutFunCompare_exists_dual
import Theorems.hex_87.hex_08.Thm_GlobalTheory_BesselCompare_exists_dual
import Theorems.hex_d0.hex_b9.Thm_GlobalTheory_MultMem_mem_mult_iff
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_05.hex_d6.Thm_UpperTheory_MU_aut


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Mult
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SphericalOps
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar}
  {θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)}
namespace GlobalTheory.SphericalOps
theorem _root_.solution : ∀ {D : D7} (V : HSp D) {S : D.what₂.Tau → SPar} (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)) (M : DSModel V S) (J : Subgroup (GA D V)) (χ : GA D V → ℂ) (Sb : Finset (HeightOneSpectrum (𝓞 D.host.F))), (∀ (P : HeightOneSpectrum (𝓞 D.host.E)), ∃ x : 𝓞 D.host.F, ∃ y : 𝓞 D.host.E, (y : D.host.E) = algebraMap D.host.F D.host.E (x : D.host.F) ∧ y ∈ P.asIdeal ∧ y ∉ P.asIdeal ^ 2) → IsInfFam θ → (∀ k ∈ J, ∀ k' ∈ J, χ (k * k') = χ k * χ k') → (∀ (P : HeightOneSpectrum (𝓞 D.host.E)) e f, OffS D Sb P → IsPrimeIdem P e f → ∀ k ∈ J, ∃ k₁ ∈ J, ∃ k₂ ∈ J, SuppF V f k₁ ∧ SuppF V (1 - f) k₂ ∧ k = k₁ * k₂) → LabelUnique (J : Set (GA D V)) χ Sb ∧ SplitDict (J : Set (GA D V)) χ Sb ∧ ∀ P d R, Hecke₂ V (J : Set (GA D V)) χ Sb P d R → (∀ T ∈ Mult θ M (J : Set (GA D V)) χ, heckeOn M R T ∈ Mult θ M (J : Set (GA D V)) χ) ∧ (∀ P' d' R', Hecke₂ V (J : Set (GA D V)) χ Sb P' d' R' → ∀ T ∈ Mult θ M (J : Set (GA D V)) χ, heckeOn M R (heckeOn M R' T) = heckeOn M R' (heckeOn M R T)) ∧ ∃ R', Hecke₂ V (J : Set (GA D V)) χ Sb P (dualLab d) R' ∧ ∀ (μ : Measure (GA D V)) (𝓕 : Set (GA D V)), μ.IsHaarMeasure → μ.IsMulRightInvariant → IsFundamentalDomain (GQ V) 𝓕 μ → SchurMult θ M (J : Set (GA D V)) χ μ 𝓕 → ∀ T ∈ Mult θ M (J : Set (GA D V)) χ, ∀ T' ∈ Mult θ M (J : Set (GA D V)) χ, ∀ c, IsMultIP M μ 𝓕 (heckeOn M R T) T' c ↔ IsMultIP M μ 𝓕 T (heckeOn M R' T') c := by
  intro D V S θ M J χ Sb hu hθ hm hs
  have keep : ∀ P d R, Hecke₂ V (J : Set (GA D V)) χ Sb P d R →
      ∀ T ∈ Mult θ M (J : Set (GA D V)) χ, heckeOn M R T ∈ Mult θ M (J : Set (GA D V)) χ := by
    intro P d R h T hT
    rw [GlobalTheory.MultMem.mem_mult_iff] at hT ⊢
    refine isMultMap_heckeOn hT (fun k hk => ?_) fun v => level_heckeLin hm (hs P) h (hT.lev v)
    obtain ⟨_, _, _, _, -, -, -, -, -, -, -, -, -, -, hc⟩ := h
    exact (hc.1 k hk).1
  refine ⟨labelUnique hu, splitDict, fun P d R h => ⟨keep P d R h, fun P' d' R' h' T hT => ?_, ?_⟩⟩
  · rw [GlobalTheory.MultMem.mem_mult_iff] at hT
    ext1 v
    exact comm_heckeLin (hu P) h h' (hT.lev v)
  · obtain ⟨R', h', hcard, K, x, hK, hR, hR'⟩ := exists_dual (hu P) h
    refine ⟨R', h', fun μ 𝓕 hμ hr h𝓕 hS T hT T' hT' c => ?_⟩
    haveI : IsTopologicalGroup (GA D V) := Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.Unfold.topGroupHA _ _
    haveI : BorelSpace (GA D V) := ⟨rfl⟩
    haveI : Countable (GQ V) := Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.Unfold.countableGamma D.sp.cm.sig V.gram
    have hS' := hS hθ hμ h𝓕
    obtain ⟨c₁, h₁⟩ := hS' _ (keep P d R h T hT) _ hT'
    obtain ⟨c₂, h₂⟩ := hS' _ hT _ (keep P _ R' h' T' hT')
    obtain ⟨c₃, h₃⟩ := hS' _ hT _ hT
    obtain ⟨c₄, h₄⟩ := hS' _ hT' _ hT'
    rw [GlobalTheory.MultMem.mem_mult_iff] at hT hT'
    have key : ∀ v v' : M.Vec, ∫ g in 𝓕, star (heckeOn M R T v g) * T' v' g ∂μ =
        ∫ g in 𝓕, star (T v g) * heckeOn M R' T' v' g ∂μ := fun v v' =>
      integral_adjoint h𝓕 K x R R' (hT.aut v).cont (hT'.aut v').cont (hT.aut v).left (hT'.aut v').left
        (fun k hk g => by rw [hT.lev v k (hK k hk).1, (hK k hk).2, one_mul])
        (fun k hk g => by rw [hT'.lev v' k (hK k hk).1, (hK k hk).2, one_mul])
        (h₃ v v).1 (h₄ v' v').1 hR hR' hcard
    exact ⟨fun H v v' => ⟨(h₂ v v').1, (key v v').symm.trans (H v v').2⟩,
      fun H v v' => ⟨(h₁ v v').1, (key v v').trans (H v v').2⟩⟩
end GlobalTheory.SphericalOps
