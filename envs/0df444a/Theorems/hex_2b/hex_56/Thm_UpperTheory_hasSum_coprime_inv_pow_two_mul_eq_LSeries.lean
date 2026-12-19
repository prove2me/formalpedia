-- Prove2me | Theorems.hex_2b.hex_56.Thm_UpperTheory_hasSum_coprime_inv_pow_two_mul_eq_LSeries
-- name    : UpperTheory.hasSum_coprime_inv_pow_two_mul_eq_LSeries
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T01:16:35.00648+00:00
-- url     : https://prove2.me/theorems/2b5692f3-72b1-5f43-b493-d9a8430a1e87
-- title:
--   Upper Theory: has Sum coprime inv pow two mul eq LSeries
-- statement:
--   The Upper Theory construction uses the has Sum coprime inv pow two mul eq LSeries property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/HasSumCoprimeInvPowTwoMulEqLSeries.lean#L10-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/HasSumCoprimeInvPowTwoMulEqLSeries.lean#L10-L34

import Definitions.hex_61.hex_0f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_CharacterNorms_FacDefs
import Definitions.hex_d0.hex_8d.Def_Development_AutomorphicArithmetic_WhittakerHecke_HasSumCoprimeInvPowTwoMulEqLSeries
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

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

theorem UpperTheory.hasSum_coprime_inv_pow_two_mul_eq_LSeries :
    ∀ (N : ℕ) (s : ℂ), 0 < N → 1 < s.re → HasSum (fun n : {n : ℕ // 0 < n ∧ n.Coprime N} => ((n : ℕ) : ℂ) ^ (-(2 * s))) (LSeries (sqN N) s) := by sorry
