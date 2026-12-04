-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConeLocal.CoefMemCmp.taylor_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T05:53:43.377097+00:00
-- url     : https://prove2.me/submissions/b81f261d-7baa-4e36-aa74-ef110bbb9a9a

import Mathlib
import Definitions.hex_c5.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_LocDefs
import Definitions.hex_01.hex_2f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_GlobSerreSt
import Definitions.hex_08.hex_b0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_TotPairing
import Definitions.hex_86.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RepUnique
import Definitions.hex_d0.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StCocycle
import Definitions.hex_9f.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoordinatesRestrictAffineOpen
import Definitions.hex_3f.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormSumRepresentativeLift
import Definitions.hex_e4.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CupListRepresentativeOfForms
import Definitions.hex_4e.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalGradedClassRepresentative
import Definitions.hex_0c.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsDerivationExt
import Definitions.hex_bd.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsLocalFrameOfCoords
import Definitions.hex_2d.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MinorGroupMul
import Definitions.hex_52.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TaylorOfLocalFrame
import Definitions.hex_a5.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BasicOpenRsLe
import Theorems.hex_b1.hex_ac.Thm_GlobalTheory_CompanionTheory_ConeLocal_CoefMemCmp_form_one
import Theorems.hex_63.hex_f6.Thm_CrystallineSemistableComparison_Pb_Cut_frame_shift_domain
import Theorems.hex_f0.hex_44.Thm_GlobalTheory_Cris_Thick_Hom_mem
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_20.hex_1f.Thm_P2M_FubiniStudyChowHeightFormula__Adr_IsExp_mul_40f3e60cbb53
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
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
set_option autoImplicit false
set_option linter.unusedVariables false
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Pb GlobalTheory.CompanionTheory.ConeLocal
open GlobalTheory.CatH (face toLast)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeLocal GlobalTheory.CompanionTheory.ConeLocal.CoefMemCmp
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {Φ : PDF R C} {d : ℕ}
namespace GlobalTheory.CompanionTheory.ConeLocal.CoefMemCmp
theorem _root_.solution {Fil : ℤ → IdF Φ.A} (hF : IsFil Φ Fil) (E : Frame Φ d) (hc : E.GrConst Fil)
    (P : Fin d → Φ.A.obj E.D → Φ.A.obj E.D) (hT : Taylor Fil E P) (σ : ∀ T : C, E.D ⟶ T) (x : Φ.A.obj E.D)
    (u : ComposableArrows C 1) :
    (Φ.A.map (σ _)).hom x - (Φ.A.map (u.map (homOfLE (Fin.zero_le (Fin.last 1))))).hom ((Φ.A.map (σ (u.obj 0))).hom x) -
      ∑ i, E.form σ ![i] (P i x) u ∈ (Fil 2).S (u.obj (Fin.last 1)) := by
  set φ := u.map (homOfLE (Fin.zero_le (Fin.last 1))) with hφ
  have h1 := hT _ (σ (u.obj (Fin.last 1))) (σ (u.obj 0) ≫ φ) x
  have e0 : ∀ y, (Φ.A.map (σ (u.obj 0) ≫ φ)).hom y = (Φ.A.map φ).hom ((Φ.A.map (σ (u.obj 0))).hom y) := fun y => by simp
  have h2 : ∀ i ∈ (Finset.univ : Finset (Fin d)), E.τ i (σ (u.obj 0) ≫ φ) (σ (u.obj (Fin.last 1))) *
      ((Φ.A.map (σ (u.obj 0) ≫ φ)).hom (P i x) - (Φ.A.map (σ (u.obj (Fin.last 1)))).hom (P i x)) ∈ (Fil 2).S (u.obj (Fin.last 1)) := by
    intro i _
    have a1 : E.τ i (σ (u.obj 0) ≫ φ) (σ (u.obj (Fin.last 1))) ∈ (Fil ((1 : ℕ) : ℤ)).S (u.obj (Fin.last 1)) := by
      have := E.mem i (σ (u.obj 0) ≫ φ) (σ (u.obj (Fin.last 1)))
      rw [← hF.one] at this
      simpa using this
    have a2 := hc 0 (σ (u.obj 0) ≫ φ) (σ (u.obj (Fin.last 1))) (x := P i x) (by
      rw [hF.top _ (by simp)]; trivial)
    have a3 := hF.mul 1 1 _ a1 (by simpa using a2)
    simpa using a3
  have h3 := Ideal.add_mem _ h1 (Ideal.sum_mem _ h2)
  convert h3 using 1
  rw [← e0]
  simp only [form_one, mul_sub, Finset.sum_sub_distrib]
  unfold Frame.a
  ring
end GlobalTheory.CompanionTheory.ConeLocal.CoefMemCmp
