-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.ExRefEff.BdForm.exists_point_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:44:20.790677+00:00
-- url     : https://prove2.me/submissions/7256cb54-a453-44b4-99cf-804f97b59f6a

import Mathlib
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_97.hex_d7.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatLineGenerator
import Definitions.hex_99.hex_a0.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CardComapMulFinsumEqFinsumFibres
import Definitions.hex_17.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GapN
import Definitions.hex_e7.hex_08.Def_Development_WeilBound_CoreStatements_VolumeEquality_ChartMeetsPoint
import Definitions.hex_5c.hex_0b.Def_Development_WeilBound_CoreStatements_VolumeEquality_CoverRootsSch
import Definitions.hex_7c.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsRingHomComplexCompEqOfCountable
import Definitions.hex_99.hex_82.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericPointComponentLocalRing
import Definitions.hex_2b.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PFibreNormDehomRoots
import Definitions.hex_35.hex_20.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ReferenceGeometryMultihomogForm
import Theorems.hex_6f.hex_75.Thm_GlobalTheory_CompanionTheory_Ar_ExRefEff_BdForm_exists_hom_ker
import Theorems.hex_35.hex_ed.Thm_GlobalTheory_CompanionTheory_Ar_ExRefEff_BdForm_centre_eq_of_ker
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_3d.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsMapOf_trans
import Theorems.hex_1d.hex_72.Thm_GlobalTheory_CompanionTheory_Ar_Flat_CPoint_isLocalRing_regAt
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_76.hex_5e.Thm_GlobalTheory_CompanionTheory_Ar_TiePoints_ratio_update
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_89.hex_93.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreNormDehomRoots_ringHom_aeval_36e1e4052634
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one
import Theorems.hex_ba.hex_6c.Thm_SheetDecomposition_ChartForm_exists_point_hom
import Theorems.hex_6f.hex_1d.Thm_SheetDecomposition_CovSch_coordsAt_of_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.ExRefEff
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.ExRefEff GlobalTheory.CompanionTheory.Ar.ExRefEff.BdForm
open MvPolynomial
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
namespace GlobalTheory.CompanionTheory.Ar.ExRefEff.BdForm
theorem _root_.solution {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {y : (Σ k, J k) → Ω}
    (T : CoordTie ℤ ξ (fun c' : (k : K) → J k => ∏ k, y ⟨k, c' k⟩)) (cc : ∀ k, J k) (p : Cpt ξ)
    (hp : InChart ξ (fun c' : (k : K) → J k => ∏ k, y ⟨k, c' k⟩) cc p)
    (hchar : ∀ r : ℕ, r.Prime → unitAt ξ p (r : Ω)) :
    ∃ (z : Spec (CommRingCat.of ℂ) ⟶ X) (w : (Σ k, J k) → ℂ), centre z = p.1 ∧ CoordsAt ξ y z w ∧
      ∀ g : MRing J, unitAt ξ p (aeval (fun s => y s / y ⟨s.1, cc s.1⟩) g) → aeval w g ≠ 0 := by
  classical
  obtain ⟨x, hx⟩ : ∃ x : ((k : K) → J k) → Ω, x = fun c' => ∏ k, y ⟨k, c' k⟩ := ⟨_, rfl⟩
  rw [← hx] at T hp
  have hc : x cc ≠ 0 := hp.1
  have hy : ∀ k, y ⟨k, cc k⟩ ≠ 0 := fun k => by
    rw [hx] at hc
    exact (Finset.prod_ne_zero_iff.1 hc) k (Finset.mem_univ k)
  have hreg : ∀ a : Algebra.adjoin ℤ (Set.range fun j => x j / x cc), (a : Ω) ∈ regAt ξ p :=
    fun a => (T.ring cc hc a).1 a.2 p hp
  let inc : Algebra.adjoin ℤ (Set.range fun j => x j / x cc) →+* regAt ξ p :=
    { toFun := fun a => ⟨a, hreg a⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  haveI : IsLocalRing (regAt ξ p) := GlobalTheory.CompanionTheory.Ar.Flat.CPoint.isLocalRing_regAt X Ω ξ T.gen p
  let P : Ideal (Algebra.adjoin ℤ (Set.range fun j => x j / x cc)) := (IsLocalRing.maximalIdeal (regAt ξ p)).comap inc
  haveI : P.IsPrime := Ideal.comap_isPrime _ _
  have hPmem : ∀ a, a ∈ P ↔ ¬ unitAt ξ p (a : Ω) := by
    intro a
    rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_iff_not]
    constructor
    · intro h
      obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.1 h
      have hb' : (a : Ω) * (b : Ω) = 1 := congrArg Subtype.val hb
      have h0 : (a : Ω) ≠ 0 := left_ne_zero_of_mul_eq_one hb'
      exact ⟨h0, hreg a, by rw [inv_eq_of_mul_eq_one_right hb']; exact b.2⟩
    · rintro ⟨h0, -, h2⟩
      exact isUnit_iff_exists_inv.2 ⟨⟨_, h2⟩, Subtype.ext (mul_inv_cancel₀ h0)⟩
  have hcount : Countable (Algebra.adjoin ℤ (Set.range fun j => x j / x cc)) := by
    have hcm : Countable (MvPolynomial ((k : K) → J k) ℤ) := by
      rw [← Cardinal.mk_le_aleph0_iff]
      refine MvPolynomial.cardinalMk_le_max.trans ?_
      first
        | exact max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl
        | exact max_le (max_le (Cardinal.lift_le_aleph0.2 Cardinal.mk_le_aleph0) (Cardinal.lift_le_aleph0.2 Cardinal.mk_le_aleph0)) le_rfl
    have hs : (((Algebra.adjoin ℤ (Set.range fun j => x j / x cc) : Subalgebra ℤ Ω)) : Set Ω).Countable := by
      rw [Algebra.adjoin_range_eq_range_aeval, AlgHom.coe_range]
      exact Set.countable_range _
    exact hs.to_subtype
  have hP : ∀ r : ℕ, r.Prime → (r : Algebra.adjoin ℤ (Set.range fun j => x j / x cc)) ∉ P := by
    intro r hr h
    refine (hPmem _).1 h ?_
    have := hchar r hr
    simpa using this
  obtain ⟨ψ, hψ⟩ := exists_hom_ker P hP
  obtain ⟨z, hz, hval⟩ := SheetDecomposition.ChartForm.exists_point_hom T cc hc ψ
  have htA : ∀ s : Σ k, J k, y s / y ⟨s.1, cc s.1⟩ ∈ Algebra.adjoin ℤ (Set.range fun j => x j / x cc) := by
    rintro ⟨k, i⟩
    have h1 : y ⟨k, i⟩ / y ⟨k, cc k⟩ = x (Function.update cc k i) / x cc := by
      rw [hx]
      exact (GlobalTheory.CompanionTheory.Ar.TiePoints.ratio_update y cc hy k i).symm
    rw [h1]
    exact Algebra.subset_adjoin ⟨_, rfl⟩
  let t' : (Σ k, J k) → Algebra.adjoin ℤ (Set.range fun j => x j / x cc) := fun s => ⟨_, htA s⟩
  refine ⟨z, fun s => ψ (t' s), centre_eq_of_ker T cc hc p hp ψ (fun a => (hψ a).trans (hPmem a)) hz hval,
    SheetDecomposition.CovSch.coordsAt_of_val cc hy (fun s => hval (t' s)) (fun k => ?_), fun g hg h0 => ?_⟩
  · have : t' ⟨k, cc k⟩ = 1 := Subtype.ext (div_self (hy k))
    rw [this, map_one]
  · have e1 : aeval (fun s => ψ (t' s)) g = ψ (aeval t' g) :=
      (GroundTheory.Heights₂.Heights.HilbertSamuel.FibreNormDehomRoots.ringHom_aeval ψ t' g).symm
    have e2 : ((aeval t' g : Algebra.adjoin ℤ (Set.range fun j => x j / x cc)) : Ω) =
        aeval (fun s => y s / y ⟨s.1, cc s.1⟩) g :=
      GroundTheory.Heights₂.Heights.HilbertSamuel.FibreNormDehomRoots.ringHom_aeval (Algebra.adjoin ℤ (Set.range fun j => x j / x cc)).val.toRingHom t' g
    rw [e1] at h0
    refine (hψ _).1 h0 |> (hPmem _).1 <| ?_
    rw [e2]
    exact hg
end GlobalTheory.CompanionTheory.Ar.ExRefEff.BdForm
