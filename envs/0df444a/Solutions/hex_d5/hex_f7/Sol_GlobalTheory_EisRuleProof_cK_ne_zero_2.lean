-- Prove2me | solution 2 for GlobalTheory.EisRuleProof.cK_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T10:21:01.177563+00:00
-- url     : https://prove2.me/submissions/69d66d54-6c2b-431a-852e-85c85a436d5d

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_a4.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ZetaValueIdeals
import Definitions.hex_18.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusPointPermutationSignStatement
import Definitions.hex_bd.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantNonzeroDifferentialsStatement
import Definitions.hex_ab.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolydiscCmUniformizationStatement
import Definitions.hex_26.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinRuleOfQExpansion
import Theorems.hex_22.hex_89.Thm_GlobalTheory_EisRuleProof_dF_pos
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
  IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult GlobalTheory.CMVal GlobalTheory.LatVal GlobalTheory.LatJet
open GlobalTheory.IndefiniteRowSideFullHecke.ClassZetaValuationBounds (IsClassZetaVals)
open GlobalTheory.IndefiniteRowSideFullHecke.DefiningCoordinates (IsDefSum polydisc defCoord cWt)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.EisRuleProof
namespace GlobalTheory.EisRuleProof
theorem _root_.solution (F : Type) [Field F] [NumberField F] (k : ℕ) : (GlobalTheory.IndefiniteRowSideFullHecke.OmegaFactorization.cK F k : ℂ) ≠ 0 := by
  have : (0 : ℝ) < GlobalTheory.IndefiniteRowSideFullHecke.OmegaFactorization.cK F k := by
    unfold GlobalTheory.IndefiniteRowSideFullHecke.OmegaFactorization.cK
    exact mul_pos (pow_pos (Nat.cast_pos.2 (Nat.factorial_pos _)) _) (Real.rpow_pos_of_pos (dF_pos F) _)
  exact_mod_cast this.ne'
end GlobalTheory.EisRuleProof
