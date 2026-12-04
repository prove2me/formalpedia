-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CupRep.cup_fc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T19:35:16.165174+00:00
-- url     : https://prove2.me/submissions/06fd25c2-004b-44b9-914c-d9951d43afa5

import Mathlib
import Definitions.hex_c5.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_LocDefs
import Definitions.hex_01.hex_2f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_GlobSerreSt
import Definitions.hex_86.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RepUnique
import Definitions.hex_08.hex_b0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_TotPairing
import Definitions.hex_e4.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CupListRepresentativeOfForms
import Theorems.hex_3c.hex_42.Thm_GlobalTheory_CompanionTheory_CupRep_mem_FC
import Theorems.hex_1a.hex_4b.Thm_GlobalTheory_CompanionTheory_CupRep_term_fc
import Theorems.hex_63.hex_f6.Thm_CrystallineSemistableComparison_Pb_Cut_frame_shift_domain
import Theorems.hex_63.hex_22.Thm_GlobalTheory_CompanionTheory_CocProd_ga_congr
import Theorems.hex_a7.hex_69.Thm_GlobalTheory_CompanionTheory_CocProd_ga_mem
import Theorems.hex_33.hex_d5.Thm_GlobalTheory_CompanionTheory_CocProd_map_map
import Theorems.hex_7a.hex_50.Thm_GlobalTheory_CompanionTheory_CocProd_prod_mem
import Theorems.hex_35.hex_5b.Thm_GlobalTheory_CompanionTheory_CocProd_sec_last
import Theorems.hex_35.hex_3f.Thm_GlobalTheory_CompanionTheory_GrpMain_Res_congr
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CupRep
open GlobalTheory.CompanionTheory.CocProd
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {Φ : PDF R C} {Fil : ℤ → IdF Φ.A} {d : ℕ}
  (E : Frame Φ d) (σ : ∀ T : C, E.D ⟶ T)
namespace GlobalTheory.CompanionTheory.CupRep
theorem _root_.solution (hF : IsFil Φ Fil) (hc : E.GrConst Fil) {j : ℕ} (I : Fin j → Fin d) (i : Fin d) (x y : Φ.A.obj E.D) :
    (CH.mulP Φ.A).cupC (rfl : j + 1 = j + 1) (fc E σ I x) (fc E σ ![i] y) -
      fc E σ (Fin.snoc (α := fun _ => Fin d) I i) (x * y) ∈ FC (Fil ((j + 1 + 1 : ℕ) : ℤ)) (j + 1) := by
  refine mem_FC.2 fun s => ?_
  set f : Fin (j + 1) → Φ.A.obj (s.obj (Fin.last (j + 1))) := fun k =>
    ga E σ (Fin.snoc (α := fun _ => Fin d) I i k) s k.castSucc k.succ (Fin.castSucc_lt_succ (i := k)).le with hf
  set X := (Φ.A.map (σ (s.obj (Fin.last (j + 1))))).hom x with hX
  set Y := (Φ.A.map (σ (s.obj (Fin.last (j + 1))))).hom y with hY
  set W := (Φ.A.map (s.map (homOfLE (Fin.le_last (CH.front (rfl : j + 1 = j + 1) (Fin.last j)))))).hom
    ((Φ.A.map (σ _)).hom x) with hW
  have h1 : (show Φ.A.obj (s.obj (Fin.last (j + 1))) from CH.term (CH.modF Φ.A) s (fc E σ I x)
      (CH.front (rfl : j + 1 = j + 1)) (CH.front_mono _)) = (∏ k : Fin j, f k.castSucc) * W := by
    rw [term_fc]
    congr 1
    refine Finset.prod_congr rfl fun k _ => ?_
    simp only [hf, Fin.snoc_castSucc]
    exact ga_congr E σ _ s _ _ (by simp [CH.front]) (by simp [CH.front])
  have h2 : (show Φ.A.obj (s.obj (Fin.last (j + 1))) from CH.term (CH.modF Φ.A) s (fc E σ ![i] y)
      (CH.back (rfl : j + 1 = j + 1)) (CH.back_mono _)) = f (Fin.last j) * Y := by
    rw [term_fc, Fin.prod_univ_one]
    congr 1
    · simp only [hf, Fin.snoc_last]
      exact ga_congr E σ _ s _ _ (by simp [CH.back]) (by simp [CH.back])
    · refine (map_map (Φ := Φ) _ _ _).trans ?_
      rw [sec_last E σ s _ (by apply Fin.ext; simp [CH.back])]
  have h3 : vl (fc E σ (Fin.snoc (α := fun _ => Fin d) I i) (x * y)) s = (∏ k, f k) * (X * Y) := by
    change E.form σ _ _ s = _
    unfold Frame.form
    rw [map_mul]
    rfl
  have hx : x ∈ (Fil ((0 : ℕ) : ℤ)).S E.D := by
    rw [hF.top _ (by simp)]; trivial
  have hWX : W - X ∈ (Fil ((1 : ℕ) : ℤ)).S _ := by
    have h := hc 0 (σ _ ≫ s.map (homOfLE (Fin.le_last (CH.front (rfl : j + 1 = j + 1) (Fin.last j)))))
      (σ (s.obj (Fin.last (j + 1)))) hx
    rw [← map_map] at h
    simpa using h
  have key : vl ((CH.mulP Φ.A).cupC (rfl : j + 1 = j + 1) (fc E σ I x) (fc E σ ![i] y) -
      fc E σ (Fin.snoc (α := fun _ => Fin d) I i) (x * y)) s = (∏ k, f k) * ((W - X) * Y) := by
    change (show Φ.A.obj (s.obj (Fin.last (j + 1))) from CH.term (CH.modF Φ.A) s (fc E σ I x)
      (CH.front (rfl : j + 1 = j + 1)) (CH.front_mono _)) *
      (show Φ.A.obj (s.obj (Fin.last (j + 1))) from CH.term (CH.modF Φ.A) s (fc E σ ![i] y)
      (CH.back (rfl : j + 1 = j + 1)) (CH.back_mono _)) - vl (fc E σ (Fin.snoc (α := fun _ => Fin d) I i) (x * y)) s = _
    rw [h1, h2, h3, Fin.prod_univ_castSucc]
    ring
  rw [key]
  exact prod_mem hF f (fun k => ga_mem E σ hF _ s _ _ _) (q := 1) (Ideal.mul_mem_right _ _ hWX)
end GlobalTheory.CompanionTheory.CupRep
