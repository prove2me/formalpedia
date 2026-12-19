-- Prove2me | Theorems.hex_05.hex_23.Thm_UpperTheory_exists_compact_siegel_decomposition_height_le
-- name    : UpperTheory.exists_compact_siegel_decomposition_height_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-19T01:02:15.279989+00:00
-- url     : https://prove2.me/theorems/0523b968-8713-5ae0-813a-6df12b250b04
-- title:
--   Upper Theory: exists compact siegel decomposition height le
-- statement:
--   The Upper Theory construction uses the exists compact siegel decomposition height le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/UnipotentInvariants/ExistsCompactSiegelDecompositionHeightLe.lean#L68-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/UnipotentInvariants/ExistsCompactSiegelDecompositionHeightLe.lean#L68-L173

import Definitions.hex_7f.hex_ca.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_ThetaLiftEqAnisotropicPart
import Definitions.hex_9a.hex_84.Def_GroundTheory_AutomorphicForms_ReductionIdele
import Definitions.hex_b8.hex_e6.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalLattice
import Definitions.hex_ce.hex_34.Def_GroundTheory_GlobalFields_TateThesis_AdelePoissonUniform
import Definitions.hex_8b.hex_85.Def_Development_AutomorphicArithmetic_UnipotentInvariants_ExistsCompactSiegelDecompositionHeightLe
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
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.R2.Ff UpperTheory.ConvolutionTheory.RankTwoDescent
open scoped Classical
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction

theorem UpperTheory.exists_compact_siegel_decomposition_height_le :
    ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (c : ℝ), 0 < c → ∃ (Y : Set (G1 E)) (C₂ : ℝ), IsCompact Y ∧ ∀ (u : A E) (b : (A E)ˣ), c ≤ ab b → ∃ (γ : Matrix.SpecialLinearGroup (Fin 2) E) (z : GL (Fin 2) (Cinf E)), ∃ w ∈ Y, gl (nU u * mD b) = gl (ratS E γ) * infGL E 2 z * gl w ∧ Ht z ≤ C₂ * ab b := by sorry
