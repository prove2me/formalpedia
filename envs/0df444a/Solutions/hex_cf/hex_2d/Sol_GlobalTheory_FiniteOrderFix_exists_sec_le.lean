-- Prove2me | solution 1 for GlobalTheory.FiniteOrderFix.exists_sec_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:57:23.282647+00:00
-- url     : https://prove2.me/submissions/15472ca8-7977-4b7f-bedd-80433b77059a

import Mathlib
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_3d.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidSt
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e7.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaVV
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_ae.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_EqOneOfPowEqOneOfCongrOne
import Definitions.hex_c0.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsEqPowOfTorsionCompEqOne
import Definitions.hex_e9.hex_39.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsOddNeZero
import Definitions.hex_a6.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_EqOfDominantGeometricPointsOfUnramified
import Definitions.hex_31.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_CardTorsionZerosTwistLe
import Definitions.hex_8e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_EqOfAgreeOnTorsion
import Definitions.hex_72.hex_48.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_EqOneOfFiniteOrderOfFixThreeTorsion
import Theorems.hex_4d.hex_97.Thm_GlobalTheory_CommutatorPairing_val_const
import Theorems.hex_5e.hex_23.Thm_GlobalTheory_MulPull_HasGen_mul
import Theorems.hex_fb.hex_d4.Thm_GlobalTheory_SectionRing_exists_sectionRing
import Theorems.hex_1f.hex_49.Thm_GlobalTheory_TorsionZero_aeval_mem_of_isHomogeneous
import Theorems.hex_b5.hex_46.Thm_GlobalTheory_TorsionZero_aeval_mul_of_isHomogeneous
import Theorems.hex_6e.hex_c8.Thm_GlobalTheory_TorsionZero_chart_facts
import Theorems.hex_82.hex_ac.Thm_GlobalTheory_TorsionZero_eq_zero_of_not_mem
import Theorems.hex_bc.hex_0c.Thm_GlobalTheory_TorsionZero_exists_ev
import Theorems.hex_76.hex_d8.Thm_GlobalTheory_TorsionZero_exists_homogenisation
import Theorems.hex_8b.hex_00.Thm_GlobalTheory_TorsionZero_val_const
import Theorems.hex_78.hex_b7.Thm_GlobalTheory_TorsionZero_val_ne_zero_iff
import Theorems.hex_a8.hex_37.Thm_GlobalTheory_TwistZero_Triv_mul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_cb.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_mul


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
open GlobalTheory.UT
open GlobalTheory GlobalTheory.FiniteOrderFix
open TorsionZero
namespace GlobalTheory.FiniteOrderFix
theorem _root_.solution {K : Type} [Field K] {X : Scheme.{0}} [IsIntegral X] (p : X ⟶ Sp K) {L : LB X}
    (hL : L.IsLB) {N : ℕ} {σ : Type} (s : σ → (lbPow L N).Sec)
    (hcov : ⨆ i, nonzeroLocus (s i) = ⊤) (haff : ∀ i, IsAffineOpen (nonzeroLocus (s i)))
    (r : ∀ i, σ → Γ(X, nonzeroLocus (s i)))
    (hr : ∀ i j k, resG X (inf_le_right : nonzeroLocus (s i) ⊓ (lbPow L N).U k ≤ _) ((s j).f k) =
      resG X inf_le_left (r i j) * resG X inf_le_right ((s i).f k))
    (hgen : ∀ i (f : Γ(X, nonzeroLocus (s i))), ∃ F : MvPolynomial σ K,
      f = MvPolynomial.eval₂ (constHom p _) (r i) F)
    (U : X.Opens) (hU : genericPoint X ∈ U) :
    ∃ (d : ℕ) (u : (lbPow L (N * d)).Sec), (∃ j, u.f j ≠ 0) ∧
      ∀ z : Sp K ⟶ X, z ≫ p = 𝟙 _ → ⊤ ≤ z ⁻¹ᵁ nonzeroLocus u → ⊤ ≤ z ⁻¹ᵁ U := by
  obtain ⟨R, _, _, _, 𝒜, _, Φ, -, -, -, hρ⟩ := SectionRing.exists_sectionRing K X p L hL
  choose ρ hρc hρ using hρ
  obtain ⟨i, hi⟩ : ∃ i, genericPoint X ∈ nonzeroLocus (s i) :=
    TopologicalSpace.Opens.mem_iSup.1 (by rw [hcov]; trivial)
  letI : Algebra K Γ(X, nonzeroLocus (s i)) := (constHom p _).toAlgebra
  obtain ⟨h1, h2, -⟩ := chart_facts p Φ ρ hL hρc hρ s i hi (fun _ => rfl) (r i) (hr i) (fun f => by
    obtain ⟨F, hF⟩ := hgen i f
    exact ⟨F, hF.symm⟩)
  obtain ⟨f, hfU, hf⟩ := (haff i).exists_basicOpen_le ⟨_, hU⟩ hi
  obtain ⟨F, hF⟩ := hgen i f
  obtain ⟨n, G, hG, hGF⟩ := exists_homogenisation F i
  have hG' : (G * MvPolynomial.X i).IsHomogeneous (n + 1) := hG.mul (MvPolynomial.isHomogeneous_X K i)
  have hGf : MvPolynomial.aeval (r i) G = f := (hGF _ (r i) h1).trans hF.symm
  have hm := aeval_mem_of_isHomogeneous 𝒜 (fun j => (Φ N (s j)).2) hG'
  obtain ⟨u, hu⟩ := (Φ (N * (n + 1))).surjective ⟨_, hm⟩
  have hu' : (Φ _ u : R) = MvPolynomial.aeval (fun j => (Φ N (s j) : R)) (G * MvPolynomial.X i) :=
    congrArg Subtype.val hu
  refine ⟨n + 1, u, ?_, fun z hz hzu => ?_⟩
  · by_contra h0
    have h3 := eq_zero_of_not_mem Φ ρ hL hρ u fun h => by
      obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.1 h
      have e : u.f k = 0 := by_contra fun e => h0 ⟨k, e⟩
      rw [e, Scheme.basicOpen_zero] at hk
      exact hk
    have h4 := (h2 _ _ hG').1 (hu'.symm.trans h3)
    rw [map_mul, MvPolynomial.aeval_X, h1, _root_.mul_one, hGf] at h4
    rw [h4, Scheme.basicOpen_zero] at hf
    exact hf
  · obtain ⟨ev, hev, hevr⟩ := exists_ev p Φ ρ hL hρc hρ z hz
    have h3 := (hev _ u).2 hzu
    rw [hu', map_mul, map_mul, MvPolynomial.aeval_X, mul_ne_zero_iff] at h3
    have hzi := (hev _ (s i)).1 h3.2
    let v : Γ(X, nonzeroLocus (s i)) →ₐ[K] K :=
      { TorsionZero.val z _ hzi with commutes' := fun a => val_const p z hz _ hzi a }
    have h4 := h3.1
    rw [MvPolynomial.comp_aeval_apply, funext fun j => hevr N (s j) (s i) _ hzi (r i j) (hr i j),
      aeval_mul_of_isHomogeneous _ _ hG, mul_ne_zero_iff] at h4
    have h5 : v f ≠ 0 := by
      rw [← hGf, MvPolynomial.comp_aeval_apply]
      exact h4.1
    exact fun y hy => hfU ((val_ne_zero_iff z _ hzi f).1 h5 hy)
end GlobalTheory.FiniteOrderFix
