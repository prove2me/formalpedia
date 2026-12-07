-- Prove2me | Theorems.hex_2e.hex_fb.Thm_P2M_GlobalTheory_CompanionTheory_LeviDecomp_cT_diagonal__d92b847d5173
-- name    : P2M_GlobalTheory_CompanionTheory_LeviDecomp_cT_diagonal__d92b847d5173
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:30:19.905535+00:00
-- url     : https://prove2.me/theorems/2efb47e6-ac6b-5fdb-a4a0-ee571ad1c3f7
-- title:
--   P2 M Global Theory Companion Theory Levi Decomp c T diagonal  d92b847d5173: P2 M Global Theory Companion Theory Levi Decomp c T diagonal  d92b847d5173
-- statement:
--   The P2 M Global Theory Companion Theory Levi Decomp c T diagonal  d92b847d5173 construction uses the P2 M Global Theory Companion Theory Levi Decomp c T diagonal  d92b847d5173 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MinimalParabolicLeviDecomposition.lean#L140-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MinimalParabolicLeviDecomposition.lean#L140-L145

import Mathlib
import Definitions.hex_3e.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipMinSubsetMinParOne
import Definitions.hex_0c.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MinimalParabolicLeviDecomposition
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
variable {n r : ℕ} {R : Type} [CommRing R] {s : R →+* R} {Jm : Matrix (Fin n) (Fin n) R}
  {X Y : Matrix (Fin n) (Fin r) R}

theorem P2M_GlobalTheory_CompanionTheory_LeviDecomp_cT_diagonal__d92b847d5173 (d : Fin r → R) : cT s (diagonal d) = diagonal (fun i => s (d i)) := by sorry

alias «GlobalTheory».«CompanionTheory».«LeviDecomp».«cT_diagonal'» := P2M_GlobalTheory_CompanionTheory_LeviDecomp_cT_diagonal__d92b847d5173
