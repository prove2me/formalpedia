-- Prove2me | Theorems.hex_25.hex_18.Thm_GlobalTheory_CompanionTheory_LeviDecomp_mul_leviM_sub_one
-- name    : GlobalTheory.CompanionTheory.LeviDecomp.mul_leviM_sub_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:31:56.286227+00:00
-- url     : https://prove2.me/theorems/2518041f-a62a-5afc-8542-44cdfb178ed7
-- title:
--   Levi Decomp: mul levi M sub one
-- statement:
--   The Levi Decomp construction uses the mul levi M sub one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MinimalParabolicLeviDecomposition.lean#L106-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MinimalParabolicLeviDecomposition.lean#L106-L120

import Mathlib
import Definitions.hex_3e.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipMinSubsetMinParOne
import Definitions.hex_0c.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MinimalParabolicLeviDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.RedCov GlobalTheory.CompanionTheory.ParCocompact
open Formalism.UG (cT)
open scoped TensorProduct NNReal ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeviDecomp
variable {n r : ℕ} {R : Type} [CommRing R]
variable {X Y : Matrix (Fin n) (Fin r) R} {Xs Ys : Matrix (Fin r) (Fin n) R}

theorem GlobalTheory.CompanionTheory.LeviDecomp.mul_leviM_sub_one {g h : Matrix (Fin n) (Fin n) R} {B C : Matrix (Fin r) (Fin r) R}
    (Di Di' : Matrix (Fin r) (Fin r) R) (hxx : Xs * X = 0) (hxy : Xs * Y = 1) (hgh : g * h = 1)
    (hgX : g * X = X * B) (hC : Xs * h = C * Xs) :
    g * leviM X Y Xs Ys Di Di' h - 1 =
      X * (B * (Di * Ys) - B * (Ys * (h * piM X Y Xs Ys)) - Ys) + (g * (Y * Di') - Y) * Xs := by sorry
