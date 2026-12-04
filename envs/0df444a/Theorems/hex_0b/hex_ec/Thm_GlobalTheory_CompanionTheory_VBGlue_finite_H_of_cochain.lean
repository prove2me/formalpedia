-- Prove2me | Theorems.hex_0b.hex_ec.Thm_GlobalTheory_CompanionTheory_VBGlue_finite_H_of_cochain
-- name    : GlobalTheory.CompanionTheory.VBGlue.finite_H_of_cochain
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T15:44:00.869193+00:00
-- url     : https://prove2.me/theorems/0bec50af-5b71-58fd-89a5-c59d9f0abc35
-- title:
--   VBGlue: finite H of cochain
-- statement:
--   The VBGlue construction uses the finite H of cochain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AffineCoverCohomologyFinite.lean#L100-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AffineCoverCohomologyFinite.lean#L100-L140

import Mathlib
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_d0.hex_8e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperFiniteness
import Definitions.hex_36.hex_b3.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechSeparated
import Definitions.hex_db.hex_61.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_NaturalLeray
import Definitions.hex_d7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_BijectiveSmulChartSec
import Definitions.hex_d2.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSheafSecPresheaf
import Definitions.hex_42.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AffineCoverCohomologyFinite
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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.VBGlue
open GroundTheory.Arith.SchemeCoh
universe w
variable {O : Type} [CommRing O] {Y : TopCat.{0}} {ι : Type} {P : (Opens Y)ᵒᵖ ⥤ AddCommGrpCat.{0}}
  {U : ι → Opens Y}

theorem GlobalTheory.CompanionTheory.VBGlue.finite_H_of_cochain (K : Cx.{w} O) (T : ∀ n, K.X n ≃+ Cochain P U n)
    (hd : ∀ n x, T (n + 1) (K.d n x) = d P U n (T n x)) (p : ℕ) (φ : O → (P ⟶ P))
    [Module O (cechH P U p)] (hsm : ∀ c y, c • y = cechHMap U (φ c) p y)
    (hT : ∀ c x, T p (c • x) = push U (φ c) p (T p x)) [Module.Finite O (cechH P U p)] :
    Module.Finite O (K.H p) := by sorry
