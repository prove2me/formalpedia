-- Prove2me | Theorems.hex_1f.hex_1d.Thm_GlobalTheory_SplitHecke_card_le_ker_transpose_eq_card_range_le
-- name    : GlobalTheory.SplitHecke.card_le_ker_transpose_eq_card_range_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:30:46.980811+00:00
-- url     : https://prove2.me/theorems/1f1dd635-36bd-5e59-bdaf-b2a7995cbcea
-- title:
--   Split Hecke: card le ker transpose eq card range le
-- statement:
--   The Split Hecke construction uses the card le ker transpose eq card range le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CardSubspacesKerTransposeEqCardRange.lean#L9-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CardSubspacesKerTransposeEqCardRange.lean#L9-L59

import Mathlib
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_d1.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardSubspacesKerTransposeEqCardRange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix GlobalTheory.SplitHecke
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SplitHecke

theorem GlobalTheory.SplitHecke.card_le_ker_transpose_eq_card_range_le :
    ∀ (k : Type) [Field k] (m n j : ℕ) (z : Matrix (Fin m) (Fin n) k), Nat.card {W : Submodule k (Fin m → k) // Module.finrank k W + j = m ∧ W ≤ LinearMap.ker zᵀ.mulVecLin} = Nat.card {W' : Submodule k (Fin m → k) // Module.finrank k W' = j ∧ LinearMap.range z.mulVecLin ≤ W'} := by sorry
