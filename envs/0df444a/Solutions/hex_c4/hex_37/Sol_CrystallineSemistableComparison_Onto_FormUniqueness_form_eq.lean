-- Prove2me | solution 1 for CrystallineSemistableComparison.Onto.FormUniqueness.form_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:40:13.653194+00:00
-- url     : https://prove2.me/submissions/a3d6170e-dff9-4bf9-8b89-ec6a90992ebc

import Definitions.hex_fd.hex_89.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_LiftsNonempty
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_d0.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StCocycle
import Definitions.hex_00.hex_21.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_FormUniq
import Theorems.hex_1b.hex_d8.Thm_CrystallineSemistableComparison_Onto_FormUniqueness_term_Fm
import Theorems.hex_47.hex_a7.Thm_CrystallineSemistableComparison_Onto_FormUniqueness_tv_cz_last
import Theorems.hex_df.hex_f2.Thm_CrystallineSemistableComparison_Auxff_term_id
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
universe u v
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto CrystallineSemistableComparison.Onto.FormUniqueness
open CrystallineSemistableComparison.Onto Pb HT CH
variable {K : Type} [Field K] {Z : Scheme.{0}} (q : Z ⟶ Spec (CommRingCat.of K)) (V : Z.Opens)
variable {q V}
namespace CrystallineSemistableComparison.Onto.FormUniqueness
theorem _root_.solution (Λ : Lifts q V) {a : ℕ} (g₀ : Sec q V) (g : Fin a → Sec q V)
    (s : ComposableArrows (inU q V).FullSubcategory a) :
    Λ.form g₀ g s = (FL q V Λ g₀ g s : (s.obj (Fin.last a)).obj.B) := by
  have e1 := CrystallineSemistableComparison.Auxff.term_id (modF (AF q V)) s (FL q V Λ g₀ g) id monotone_id (fun _ => rfl)
  have e2 := term_Fm (AF q V) (cz fun T => Λ.v T g₀) a (fun j => cz fun T => Λ.v T (g j)) s id monotone_id
  have e3 : (FL q V Λ g₀ g s : (s.obj (Fin.last a)).obj.B) = tv (AF q V) s (FL q V Λ g₀ g) id monotone_id :=
    e1.symm
  rw [e3, e2]
  simp only [id]
  rw [tv_cz_last]
  rfl
end CrystallineSemistableComparison.Onto.FormUniqueness
