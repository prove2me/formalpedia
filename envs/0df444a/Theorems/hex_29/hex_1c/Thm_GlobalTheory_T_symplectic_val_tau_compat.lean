-- Prove2me | Theorems.hex_29.hex_1c.Thm_GlobalTheory_T_symplectic_val_tau_compat
-- name    : GlobalTheory.T.symplectic_val_tau_compat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T02:50:17.547544+00:00
-- url     : https://prove2.me/theorems/291c6230-66a9-5cb4-8a80-9dab5927a21c
-- title:
--   T: symplectic val tau compat
-- statement:
--   The T construction uses the symplectic val tau compat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/SymplecticValTauCompatStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/SymplecticValTauCompatStatement.lean#L9-L10

import Mathlib
import Definitions.hex_ba.hex_10.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SymplecticValTauCompat
import Definitions.hex_e1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsTopologicalRingAE
import Definitions.hex_b5.hex_08.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_StarPurelyImaginaryEqNeg
import Definitions.hex_e7.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SymplecticValTauCompatStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix GlobalTheory.FockCompare GlobalTheory.IndefiniteRowSideFullHecke.FockOrthogonalDecomposition
open scoped TensorProduct ContDiff ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.symplectic_val_tau_compat : ∀ (D : D7) (θ : InfFam D), IsInfFam θ → ∀ (V W : HSp D) (τ : D.what₂.Tau) (x y : WA V W), valTau θ τ (sympl V W x y) = symplC V W τ (wAt θ V W τ x) (wAt θ V W τ y) := by sorry
