-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ChartBijOf.glue_rings
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T13:23:51.375057+00:00
-- url     : https://prove2.me/submissions/817e46a2-0cf1-45ff-9f65-985d66f43b7f

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_d4.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InterEqBasicOpen
import Definitions.hex_dd.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartIsLocalizationAway
import Theorems.hex_a9.hex_5f.Thm_CrystallineSemistableComparison_B_ClD_h0
import Theorems.hex_93.hex_e6.Thm_CrystallineSemistableComparison_B_ClD_res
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
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ChartBijOf
open CrystallineSemistableComparison.Pb CrystallineSemistableComparison.HT
namespace GlobalTheory.CompanionTheory.ChartBijOf
theorem _root_.solution {K : Type} [CommRing K] {ι : Type} (A : Type) [CommRing A] [Algebra K A] (B : Finset ι → Type)
    [∀ S, CommRing (B S)] [∀ S, Algebra K (B S)] (ρ : ∀ {S T : Finset ι}, S ⊆ T → (B S →ₐ[K] B T))
    (ρ_id : ∀ (S : Finset ι) (h : S ⊆ S) y, ρ h y = y)
    (ρ_comp : ∀ {S T U : Finset ι} (h : S ⊆ T) (h' : T ⊆ U) y, ρ h' (ρ h y) = ρ (h.trans h') y)
    (τ : ∀ S : Finset ι, S.Nonempty → (A →ₐ[K] B S))
    (hτ : ∀ {S T : Finset ι} (h : S ⊆ T) (hS : S.Nonempty) (hT : T.Nonempty) x, ρ h (τ S hS x) = τ T hT x) :
    ∃ (R : Finset ι → CommAlgCat.{0} K) (res : ∀ {S T : Finset ι}, S ⊆ T → (R S →ₐ[K] R T)) (base : R ∅ ≃ₐ[K] A)
      (b : ∀ S : Finset ι, S.Nonempty → (R S ≃ₐ[K] B S)),
      (∀ (S : Finset ι) (h : S ⊆ S) y, res h y = y) ∧
      (∀ {S T U : Finset ι} (h : S ⊆ T) (h' : T ⊆ U) y, res h' (res h y) = res (h.trans h') y) ∧
      (∀ (S T : Finset ι) (h : S ⊆ T) (hS : S.Nonempty) (hT : T.Nonempty) y, b T hT (res h y) = ρ h (b S hS y)) ∧
      (∀ (T : Finset ι) (hT : T.Nonempty) g, b T hT (res (Finset.empty_subset T) (base.symm g)) = τ T hT g) := by
  classical
  let Rf : Finset ι → CommAlgCat.{0} K := fun S => if S.Nonempty then CommAlgCat.of K (B S) else CommAlgCat.of K A
  let b : ∀ S : Finset ι, S.Nonempty → (Rf S ≃ₐ[K] B S) := fun S hS => eqvOf (if_pos hS)
  let bA : ∀ S : Finset ι, ¬ S.Nonempty → (Rf S ≃ₐ[K] A) := fun S hS => eqvOf (if_neg hS)
  let res : ∀ {S T : Finset ι}, S ⊆ T → (Rf S →ₐ[K] Rf T) := fun {S T} h =>
    if hS : S.Nonempty then ((b T (hS.mono h)).symm : B T →ₐ[K] Rf T).comp ((ρ h).comp (b S hS : Rf S →ₐ[K] B S))
    else if hT : T.Nonempty then ((b T hT).symm : B T →ₐ[K] Rf T).comp ((τ T hT).comp (bA S hS : Rf S →ₐ[K] A))
    else ((bA T hT).symm : A →ₐ[K] Rf T).comp (bA S hS : Rf S →ₐ[K] A)
  have r1 : ∀ {S T : Finset ι} (h : S ⊆ T) (hS : S.Nonempty) (y : Rf S), res h y = (b T (hS.mono h)).symm (ρ h (b S hS y)) := by
    intro S T h hS y
    simp only [res, dif_pos hS]
    rfl
  have r2 : ∀ {S T : Finset ι} (h : S ⊆ T) (hS : ¬ S.Nonempty) (hT : T.Nonempty) (y : Rf S),
      res h y = (b T hT).symm (τ T hT (bA S hS y)) := by
    intro S T h hS hT y
    simp only [res, dif_neg hS, dif_pos hT]
    rfl
  have r3 : ∀ {S T : Finset ι} (h : S ⊆ T) (hS : ¬ S.Nonempty) (hT : ¬ T.Nonempty) (y : Rf S),
      res h y = (bA T hT).symm (bA S hS y) := by
    intro S T h hS hT y
    simp only [res, dif_neg hS, dif_neg hT]
    rfl
  have h0 : ¬ (∅ : Finset ι).Nonempty := Finset.not_nonempty_empty
  refine ⟨Rf, res, bA ∅ h0, b, ?_, ?_, ?_, ?_⟩
  · intro S h y
    by_cases hS : S.Nonempty
    · rw [r1 h hS, ρ_id, AlgEquiv.symm_apply_apply]
    · rw [r3 h hS hS, AlgEquiv.symm_apply_apply]
  · intro S T U h h' y
    by_cases hS : S.Nonempty
    · rw [r1 h hS, r1 h' (hS.mono h), r1 _ hS, AlgEquiv.apply_symm_apply, ρ_comp]
    by_cases hT : T.Nonempty
    · rw [r2 h hS hT, r1 h' hT, r2 _ hS (hT.mono h'), AlgEquiv.apply_symm_apply, hτ h' hT (hT.mono h')]
    by_cases hU : U.Nonempty
    · rw [r3 h hS hT, r2 h' hT hU, r2 _ hS hU, AlgEquiv.apply_symm_apply]
    · rw [r3 h hS hT, r3 h' hT hU, r3 _ hS hU, AlgEquiv.apply_symm_apply]
  · intro S T h hS hT y
    rw [r1 h hS, AlgEquiv.apply_symm_apply]
  · intro T hT g
    rw [r2 _ h0 hT, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
end GlobalTheory.CompanionTheory.ChartBijOf
