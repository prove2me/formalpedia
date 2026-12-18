-- Prove2me | solution 1 for GlobalTheory.EisRuleProof.omegaFactor_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T22:38:41.423241+00:00
-- url     : https://prove2.me/submissions/2c834565-155a-452f-87fb-8ad5cd7f25e7

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_a4.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ZetaValueIdeals
import Definitions.hex_18.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusPointPermutationSignStatement
import Definitions.hex_bd.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantNonzeroDifferentialsStatement
import Definitions.hex_ab.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolydiscCmUniformizationStatement
import Definitions.hex_26.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinRuleOfQExpansion
import Theorems.hex_22.hex_89.Thm_GlobalTheory_EisRuleProof_dF_pos
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ne_zero
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_FamFree_IsSecBasis_ne_zero
import Theorems.hex_b7.hex_49.Thm_GlobalTheory_KeyRoot_IsValAt_ne_zero
import Theorems.hex_61.hex_61.Thm_GlobalTheory_ThetaFn_HasAnConst_ne_zero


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
theorem _root_.solution {F : Type} [Field F] [NumberField F] (𝔞 : FracId F) :
    (GlobalTheory.IndefiniteRowSideFullHecke.OmegaFactorization.omegaFactor 𝔞 : ℂ) ≠ 0 := by
  have hn : GlobalTheory.IndefiniteRowSideFullHecke.OmegaFactorization.nrm 𝔞 ≠ 0 := by
    unfold GlobalTheory.IndefiniteRowSideFullHecke.OmegaFactorization.nrm
    exact_mod_cast mt FractionalIdeal.absNorm_eq_zero_iff.1 𝔞.ne_zero
  unfold GlobalTheory.IndefiniteRowSideFullHecke.OmegaFactorization.omegaFactor
  exact_mod_cast mul_ne_zero (Real.rpow_pos_of_pos (dF_pos F) _).ne' hn
end GlobalTheory.EisRuleProof
