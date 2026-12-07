-- Prove2me | Theorems.hex_27.hex_b5.Thm_GlobalTheory_CompanionTheory_WhittakerTorus_vecMul_diagonal_bottom_row
-- name    : GlobalTheory.CompanionTheory.WhittakerTorus.vecMul_diagonal_bottom_row
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:03:47.793747+00:00
-- url     : https://prove2.me/theorems/27b5960d-a594-5287-8935-dd09d49a353c
-- title:
--   Whittaker Torus: vec Mul diagonal bottom row
-- statement:
--   The Whittaker Torus construction uses the vec Mul diagonal bottom row property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerWellDefined.lean#L28-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerWellDefined.lean#L28-L31

import Mathlib
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_e8.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerWellDefined
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.SchwartzSpaceL2
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WhittakerTorus
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.WhittakerTorus.vecMul_diagonal_bottom_row (a : Fˣ) (u v : F) :
    ![u, v] ᵥ* ((dg2 a (1 : Fˣ) : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) = ![u * a, v] := by sorry
