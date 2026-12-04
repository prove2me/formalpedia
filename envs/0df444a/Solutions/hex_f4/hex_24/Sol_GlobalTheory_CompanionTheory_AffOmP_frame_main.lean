-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AffOmP.frame_main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:20:24.972151+00:00
-- url     : https://prove2.me/submissions/abc6be95-fd25-47a3-8cde-c86f61459fdf

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_c0.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DFormMem
import Definitions.hex_c5.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormAlternating
import Definitions.hex_09.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFormAdd
import Definitions.hex_e5.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFormFrame
import Definitions.hex_08.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFormLocalOfFrame
import Definitions.hex_2a.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFormVanishOfFrame
import Definitions.hex_a8.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalGradedVanishing
import Definitions.hex_3a.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PolynomialTransfer
import Definitions.hex_35.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AffineFormsOfFormUniqueness
import Theorems.hex_8d.hex_9b.Thm_GlobalTheory_CompanionTheory_AffOmP_form_expand
import Theorems.hex_10.hex_8b.Thm_GlobalTheory_CompanionTheory_AffOmP_rep_unique
import Theorems.hex_b1.hex_31.Thm_GlobalTheory_CompanionTheory_AffOmP_rep_sum
import Theorems.hex_5c.hex_25.Thm_GlobalTheory_CompanionTheory_AffOmP_ext_alt
import Theorems.hex_17.hex_42.Thm_GlobalTheory_CompanionTheory_AffOmP_frame_cl
import Theorems.hex_7b.hex_8b.Thm_GlobalTheory_CompanionTheory_AffOmP_frame_bij
import Theorems.hex_a5.hex_4b.Thm_GlobalTheory_CompanionTheory_AffOmP_frame_rule
import Theorems.hex_a9.hex_5f.Thm_CrystallineSemistableComparison_B_ClD_h0
import Theorems.hex_63.hex_f6.Thm_CrystallineSemistableComparison_Pb_Cut_frame_shift_domain
import Theorems.hex_67.hex_5b.Thm_GlobalTheory_CompanionTheory_ConeLocal_rep_congr
import Theorems.hex_88.hex_cc.Thm_GlobalTheory_CompanionTheory_ConeLocal_rep_unique
import Theorems.hex_3e.hex_f5.Thm_GlobalTheory_CompanionTheory_GrForm_rep_congr
import Theorems.hex_f4.hex_86.Thm_GlobalTheory_CompanionTheory_LocGrStep_rep_sum
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] CrystallineSemistableComparison.Pb.Cut.frame_shift_domain
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Onto
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AffOmP
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {Φ : PDF R C} {Fil : ℤ → IdF Φ.A} {d : ℕ}
namespace GlobalTheory.CompanionTheory.AffOmP
theorem _root_.solution (Q : Poly Φ) (hF : IsFil Φ Fil) (E : Frame Φ d) (σ : ∀ T : C, E.D ⟶ T) (hc : E.GrConst Fil) (a : ℕ)
    (hQ : ∀ r' ≤ (a : ℤ) + 1, Q.Crit Fil r') (hbot : (Fil 1).S E.D = ⊥)
    {A : Type} [CommRing A] [Algebra R A] (θ : A ≃ₐ[R] Φ.A.obj E.D) (τ : Fin d → A) (ht : E.Coords fun i => θ (τ i))
    (b : Module.Basis (Fin d) A Ω[A⁄R]) (hb : ∀ i, b i = KaehlerDifferential.D R A (τ i)) :
    ∃ e : Om R A a ≃ₗ[R] CH.H (gr Fil (a : ℤ)) a, ∀ (g₀ : A) (g : Fin a → A) (c : CH.H (gr Fil (a : ℤ)) a),
      Rep (Fil (a : ℤ)) (Fil ((a : ℤ) + 1)) (liftF E σ θ g₀ g) c → e (form R g₀ g) = c := by
  obtain ⟨Cl, hCl, h0, hs⟩ := frame_cl hF E σ hc a
  have hbij := frame_bij Q hF E σ hc a hQ hbot Cl hCl
  let Cl' : (Fin a → Fin d) → A →ₗ[R] CH.H (gr Fil (a : ℤ)) a := fun I => (Cl I).comp θ.toLinearMap
  have hb' : Function.Bijective fun x : Idx a d → A => ∑ J : Idx a d, Cl' J.1 (x J) := by
    have e : (fun x : Idx a d → A => ∑ J : Idx a d, Cl' J.1 (x J)) =
        (fun x : Idx a d → Φ.A.obj E.D => ∑ J : Idx a d, Cl J.1 (x J)) ∘ (fun x J => θ (x J)) := rfl
    rw [e]
    refine hbij.comp ⟨fun x y h => funext fun J => θ.injective (congrFun h J), fun y => ⟨fun J => θ.symm (y J), ?_⟩⟩
    funext J
    simp
  obtain ⟨e, he⟩ := ext_alt b Cl' (fun I hI => by
      ext x
      simp [Cl', h0 I hI]) (fun I π x => hs I π (θ x)) hb'
  refine ⟨e, fun g₀ g c hrep => ?_⟩
  have hp : ∀ k, KaehlerDifferential.D R A (g k) = ∑ i, (b.repr (KaehlerDifferential.D R A (g k)) i) • b i := fun k =>
    (b.sum_repr _).symm
  have hrule := frame_rule hF E σ hc θ.toAlgHom τ ht g₀ g (fun k i => b.repr (KaehlerDifferential.D R A (g k)) i)
    (fun k => by simpa only [hb] using hp k)
  rw [form_expand b g₀ g _ hp, map_sum]
  simp only [he]
  have hsum := rep_sum (a := Fil (a : ℤ)) (b := Fil ((a : ℤ) + 1)) Finset.univ
    (fun I : Fin a → Fin d => E.form σ I (θ (g₀ * ∏ k, b.repr (KaehlerDifferential.D R A (g k)) (I k))))
    (fun I => Cl I (θ (g₀ * ∏ k, b.repr (KaehlerDifferential.D R A (g k)) (I k)))) (fun I _ => hCl I _)
    ⟨0, map_zero _, rfl, fun s => rfl⟩
  refine rep_unique hsum (GlobalTheory.CompanionTheory.GrForm.rep_congr (fun s => hrule s) hrep)
end GlobalTheory.CompanionTheory.AffOmP
