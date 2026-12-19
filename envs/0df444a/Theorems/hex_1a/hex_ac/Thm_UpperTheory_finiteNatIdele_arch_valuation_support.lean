-- Prove2me | Theorems.hex_1a.hex_ac.Thm_UpperTheory_finiteNatIdele_arch_valuation_support
-- name    : UpperTheory.finiteNatIdele_arch_valuation_support
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-19T01:20:53.893557+00:00
-- url     : https://prove2.me/theorems/1aacd8d3-2bc2-5e96-9d99-d34d810ef744
-- title:
--   Upper Theory: finite Nat Idele arch valuation support
-- statement:
--   The Upper Theory construction uses the finite Nat Idele arch valuation support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/FiniteNatIdeleArchValuationSupport.lean#L63-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/FiniteNatIdeleArchValuationSupport.lean#L63-L72

import Definitions.hex_85.hex_a3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnramifiedSplitting_SgLaws
import Definitions.hex_fd.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CharpolySmulMap
import Definitions.hex_61.hex_0f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_CharacterNorms_FacDefs
import Definitions.hex_25.hex_61.Def_Development_AutomorphicArithmetic_WhittakerHecke_FiniteNatIdeleArchValuationSupport
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_3d.hex_ff.Thm_Formalism_L2_DIV_DivisionPackageKernel_pin
import Theorems.hex_7f.hex_29.Thm_Formalism_L2_DIV_EvTie3_pin
import Theorems.hex_da.hex_a8.Thm_GlobalTheory_Fc_Row0_row
import Theorems.hex_09.hex_35.Thm_GlobalTheory_Fc_RowE_row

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
open scoped Classical
open UpperTheory.ConvolutionTheory.R2.G (FS2 Rw nE row)
open UpperTheory.V.Af.Smo (EigAt)
open scoped ComplexOrder

theorem UpperTheory.finiteNatIdele_arch_valuation_support :
    ∀ n : ℕ, 0 < n → ((pin n : (A ℚ)ˣ) : A ℚ).1 = 1 ∧ (∀ v : H.P ℚ, Valued.v (H.cp v ((pin n : (A ℚ)ˣ) : A ℚ)) = Valued.v (n : H.Kv v)) ∧ ∀ v : H.P ℚ, ¬ Bad n v → H.cp v ((pin n : (A ℚ)ˣ) : A ℚ) = 1 := by sorry
