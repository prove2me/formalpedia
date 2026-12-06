-- Prove2me | solution 1 for CrystallineSemistableComparison.Onto.RCupLaws.phi_d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T06:35:56.206641+00:00
-- url     : https://prove2.me/submissions/8e69d74b-76a2-4599-adb8-7f40124ff95f

import Mathlib
import Definitions.hex_84.hex_e0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_HodgeKill
import Definitions.hex_52.hex_68.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_TfBaseField
import Definitions.hex_4b.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlexanderWhitneyDiagonalSwapHomotopyStatement
import Definitions.hex_85.hex_6b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NullClassVanishing_CupLaws
import Theorems.hex_aa.hex_e2.Thm_P2M_CrystallineSemistableComparison_Onto_RCupLaws_phi_d__52143344955d
import Theorems.hex_bc.hex_d4.Thm_P2M_CrystallineSemistableComparison_Onto_RCupLaws_phi_d__1d4b82e32b9e
import Theorems.hex_6e.hex_f2.Thm_GlobalTheory_CompanionTheory_AltForm_Cob_add
import Theorems.hex_02.hex_bb.Thm_GlobalTheory_CompanionTheory_AltForm_In_add
import Theorems.hex_1c.hex_95.Thm_GlobalTheory_CompanionTheory_AltForm_In_zero
import Theorems.hex_82.hex_c7.Thm_GlobalTheory_CompanionTheory_AltForm_Rep_zero
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_2c.hex_89.Thm_P2M_UpperTheory_Reformulated_B_AlternatingSumZero_alt_sum_zero__63f680df5f4c
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory AlgebraicGeometry
universe w v u
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto CrystallineSemistableComparison.Onto.RCupLaws
open GlobalTheory.EtC
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C] {F₁ F₂ F₃ : C ⥤ ModuleCat.{w} R}
variable (P : CH.Pairing F₁ F₂ F₃) {p q : ℕ} (f : CH.Cn F₁ p) (g : CH.Cn F₂ q)
namespace CrystallineSemistableComparison.Onto.RCupLaws
theorem _root_.solution (hf : CH.d F₁ p f = 0) (hg : CH.d F₂ q g = 0) {N : ℕ} (s : ComposableArrows C N) (c : Pr N →₀ ℤ) :
    phi P f g s (Pr.d N c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero]
  | add c c' hc hc' => rw [map_add, map_add, hc, hc', add_zero]
  | single z t =>
    rw [Pr.d, Finsupp.linearCombination_single, map_smul, map_add, map_smul, phi_d₁ P f g hf, phi_d₂ P f g hg,
      smul_zero, add_zero, smul_zero]
end CrystallineSemistableComparison.Onto.RCupLaws
