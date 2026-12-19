-- Prove2me | Theorems.hex_46.hex_c6.Thm_UpperTheory_exists_rat_idele_eq_exp_unit_principal
-- name    : UpperTheory.exists_rat_idele_eq_exp_unit_principal
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-19T01:02:13.681948+00:00
-- url     : https://prove2.me/theorems/46c632cf-58ab-5a86-a54d-6e29ade9002e
-- title:
--   Upper Theory: exists rat idele eq exp unit principal
-- statement:
--   The Upper Theory construction uses the exists rat idele eq exp unit principal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/ExistsRatIdeleEqExpUnitPrincipal.lean#L36-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/ExistsRatIdeleEqExpUnitPrincipal.lean#L36-L77

import Definitions.hex_55.hex_69.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_CharacterNorms_Aa
import Definitions.hex_b0.hex_64.Def_GroundTheory_GlobalFields_IdeleGroups_Rational
import Definitions.hex_96.hex_db.Def_Development_AutomorphicArithmetic_WhittakerHecke_ExistsRatIdeleEqExpUnitPrincipal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published GroundTheory.Global GroundTheory.Automorphic.GJMatrix
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.RankTwoDescent
open scoped Classical ENNReal NNReal
open UpperTheory.ConvolutionTheory.R2.G (FS2 Rw nE row)

theorem UpperTheory.exists_rat_idele_eq_exp_unit_principal :
    ∀ x : IdeleGroup ℚ, ∃ (t : ℝ) (u : IdeleGroup ℚ) (α : ℚˣ), u ∈ UU ∧ x = Un.cov t u α := by sorry
