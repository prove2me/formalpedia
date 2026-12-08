-- Prove2me | solution 3 for CrystallineSemistableComparison.Om.Cech.cechPullH_cls
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T19:05:11.771548+00:00
-- url     : https://prove2.me/submissions/2c1f93b2-b97b-43fd-8d08-0ab022713761

import Mathlib
import Definitions.hex_45.hex_e2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_HodgeC
import Definitions.hex_db.hex_61.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_NaturalLeray
import Definitions.hex_37.hex_28.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_HigherDirectImagesVanishOfIsAffineHom
import Definitions.hex_7d.hex_93.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SurjectiveOfLocallySurjective
import Definitions.hex_5d.hex_26.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_CechDifferentialPullback_PullCochMemCoboundaries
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
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open CrystallineSemistableComparison CrystallineSemistableComparison.Om CrystallineSemistableComparison.Om.Cech
open GroundTheory.Arith.SchemeCoh
variable {X Y : TopCat.{0}} (f : X ⟶ Y) {P : (Opens Y)ᵒᵖ ⥤ AddCommGrpCat.{0}}
  {Q : (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{0}} (φ : P ⟶ (Opens.map f).op ⋙ Q)
  {κ ι : Type} (V : κ → Opens Y) (U : ι → Opens X) (τ : ι → κ)
  (hτ : ∀ i, U i ≤ (Opens.map f).obj (V (τ i)))
theorem solution {n : ℕ} (σ : Cochain P V n) (hσ : d P V n σ = 0) :
    cechPullH f φ V U τ hτ n (cls σ hσ) =
      cls (pullCoch f φ V U τ hτ n σ) (by rw [← pullCoch_d, hσ, map_zero]) := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold cechPullH; try unfold cls; try unfold pullCoch; first | rfl | omega | ring | norm_num | simp_all | grind)
