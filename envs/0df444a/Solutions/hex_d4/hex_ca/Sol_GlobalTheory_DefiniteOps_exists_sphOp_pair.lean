-- Prove2me | solution 1 for GlobalTheory.DefiniteOps.exists_sphOp_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:15:31.024669+00:00
-- url     : https://prove2.me/submissions/24b6fccb-a1f7-4b44-bbb7-34b6a525d71c

import Mathlib
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_38.hex_98.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsDCOfMemDoubleCoset
import Definitions.hex_2b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicInnerDoubleCosetOpAdjoint
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_2e.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ReprMemOfBasisRational
import Definitions.hex_a3.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DcOpCommOfCommute
import Definitions.hex_e8.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DivisorsAtInvDualLabelAndStabilizerMul
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SphericalLabelOperatorsOnHyperspecialFixedVectorStatement
import Definitions.hex_39.hex_48.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SphericalHeckeCombinationsCommuteFixedVectorsStatement
import Definitions.hex_3e.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SphericalHeckeConjPlaceEqDualLabelStatement
import Definitions.hex_65.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RealizationFamilyNormalOperators
import Theorems.hex_f8.hex_17.Thm_GlobalTheory_DefiniteOps_rep_change
import Theorems.hex_14.hex_87.Thm_GlobalTheory_DefiniteOps_rep_spec
import Theorems.hex_ea.hex_cd.Thm_GlobalTheory_DefiniteOps_supp_of_sphOp
import Theorems.hex_c2.hex_9c.Thm_GlobalTheory_DefiniteOps_mem_hyp
import Theorems.hex_ba.hex_48.Thm_GlobalTheory_DefiniteOps_pairwise_dualLab
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_75.hex_f0.Thm_GlobalTheory_DivDual_divAt_inv_and_mul
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_80.hex_ab.Thm_GlobalTheory_IdemSupport_delta_idem
import Theorems.hex_68.hex_b0.Thm_GlobalTheory_IdemSupport_exists_comp
import Theorems.hex_2c.hex_99.Thm_GlobalTheory_IdemSupport_of_isPrimeIdem
import Theorems.hex_54.hex_d5.Thm_GlobalTheory_IdemSupport_supported_group_and_prime_idempotents
import Theorems.hex_6d.hex_53.Thm_GlobalTheory_T_spherical_label_operators_on_hyperspecial_fixed_vectors


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
open GlobalTheory.Hk3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.DefiniteOps
open GlobalTheory.SplitHeckeAdj GlobalTheory.IdemSupport
variable {D : D7}
namespace GlobalTheory.DefiniteOps
theorem _root_.solution {V : HSp D} {P : Pl D.host.E} {d : List ℤ} {e f : AE D} (hP : IsPrimeIdem P e f)
    (K : Subgroup (GA D V)) (hK : ∀ g, g ∈ hyp V P ↔ g ∈ K) (h : IsLab V P d) :
    ∃ α R', SuppF V f α ∧ IsCosetRep V {k | k ∈ KsphC V ∅ ∧ SuppF V f k} α (Hk3.rep V P d) ∧ SphOp V P (dualLab d) R' ∧
      IsCosetRep V {k | k ∈ KsphC V ∅ ∧ SuppF V f k} α⁻¹ R' := by
  have hu := ((supported_group_and_prime_idempotents V).2.2.1 P e f hP).2.2.2.1
  have hK' : ∀ g, g ∈ {k | k ∈ KsphC V ∅ ∧ SuppF V f k} ↔ g ∈ K := fun g => (mem_hyp hP g).symm.trans (hK g)
  obtain ⟨e', f', ϖ, α, h0, h1, h2, h3, h4, h5, h6, h7, h8, -, h10⟩ := rep_spec h
  obtain ⟨he, hf⟩ := hu e' f' h1
  rw [hf] at h5 h6 h7 h10
  rw [he] at h8
  obtain ⟨d', l1, -, l2⟩ := (GlobalTheory.T.spherical_label_operators_on_hyperspecial_fixed_vectors V P).2.2.2.2 e f α hP h7
  have l3 := rep_spec (((GlobalTheory.T.spherical_label_operators_on_hyperspecial_fixed_vectors V P).2.2.2.1 d').1.1 l1)
  have l4 := supp_of_sphOp hP l3
  obtain ⟨e'', f'', -, α', -, g1, -, -, -, -, -, -, -, -, g2⟩ := l3
  rw [(hu e'' f'' g1).2] at g2
  have l5 : ∀ γ ∈ Hk3.rep V P (dualLab d'), ∃ k₁ ∈ {k | k ∈ KsphC V ∅ ∧ SuppF V f k},
      ∃ k₂ ∈ {k | k ∈ KsphC V ∅ ∧ SuppF V f k}, γ = k₁ * α⁻¹ * k₂ := fun γ hγ => by
    obtain ⟨k₁, a₁, k₂, a₂, hh⟩ := l2 γ hγ
    exact ⟨k₁, (mem_hyp hP _).1 a₁, k₂, (mem_hyp hP _).1 a₂, hh⟩
  have l6 : IsCosetRep V {k | k ∈ KsphC V ∅ ∧ SuppF V f k} α⁻¹ (Hk3.rep V P (dualLab d')) :=
    ⟨fun γ hγ => ⟨(g2.1 γ hγ).1, l5 γ hγ⟩, rep_change K _ hK' α' α⁻¹ _ l5 g2.2⟩
  have hee : e * e = e := by
    obtain ⟨Φ, hΦ⟩ := exists_comp D
    exact delta_idem hΦ (of_isPrimeIdem hΦ hP).1
  have hϖ : (ϖ : D.host.E) ≠ 0 := fun h0 => h3 (by
    rw [show ϖ = 0 from RingOfIntegers.ext h0]; exact Ideal.zero_mem _)
  exact ⟨α, _, h7, h10, ⟨e, f, ϖ, α⁻¹, h0, hP, h2, h3, pairwise_dualLab h4, h5, h6, (suppGroup V f).inv_mem h7,
    (GlobalTheory.DivDual.divAt_inv_and_mul V e ϖ d α hee hϖ h8).1, l4, l6⟩, l6⟩
end GlobalTheory.DefiniteOps
