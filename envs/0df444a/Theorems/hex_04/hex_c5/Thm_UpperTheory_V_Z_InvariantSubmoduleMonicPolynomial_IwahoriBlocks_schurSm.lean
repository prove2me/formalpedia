-- Prove2me | Theorems.hex_04.hex_c5.Thm_UpperTheory_V_Z_InvariantSubmoduleMonicPolynomial_IwahoriBlocks_schurSm
-- name    : UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.IwahoriBlocks.schurSm
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-19T02:50:23.898822+00:00
-- url     : https://prove2.me/theorems/04c55467-6757-57e2-a5eb-77ce619edd89
-- title:
--   Iwahori Blocks: schur Sm
-- statement:
--   The Iwahori Blocks construction uses the schur Sm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/InductionEstimates/IwahoriBlocks/IwahoriCentralBorel/SchurSm.lean#L13-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/InductionEstimates/IwahoriBlocks/IwahoriCentralBorel/SchurSm.lean#L13-L27

import Definitions.hex_e7.hex_ad.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_IwahoriBlocks_SimpleIn
import Definitions.hex_79.hex_39.Def_Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_HeckeFinAlt
import Definitions.hex_69.hex_7e.Def_GroundTheory_AutomorphicForms_SmoothRepSchur
import Definitions.hex_4e.hex_d5.Def_GroundTheory_AutomorphicForms_CompactFormulaCountable
import Definitions.hex_d9.hex_95.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_IwahoriBlocks_IwahoriCentralBorel_SchurSm
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Filter Topology
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum
open UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.C PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Adel UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.E UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.IwahoriBlocks
open GlobalTheory.PRep GlobalTheory.SmGL Formalism.BasicNotions GlobalTheory.CuspRep
open scoped TensorProduct Classical

theorem UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.IwahoriBlocks.schurSm :
    ∀ {K : Type} [Field K] [NumberField K] (n : ℕ) (w : Pl K) {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (Gw n w) V), GlobalTheory.PRep.IsSmooth ρ → ρ.IsIrreducible → Schur ρ := by sorry
