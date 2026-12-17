-- Prove2me | Theorems.hex_3c.hex_f5.Thm_GlobalTheory_T_lie_basis_card_eq_dim
-- name    : GlobalTheory.T.lie_basis_card_eq_dim
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T14:21:45.040995+00:00
-- url     : https://prove2.me/theorems/3cf52fdb-ade8-5f6e-b769-7cb1a944da55
-- title:
--   T: lie basis card eq dim
-- statement:
--   The T construction uses the lie basis card eq dim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieBasisCardEqDimStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieBasisCardEqDimStatement.lean#L7-L8

import Mathlib
import Definitions.hex_21.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieBasisCardEqDim
import Mathlib
import Definitions.hex_b4.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StepLatZero
import Definitions.hex_30.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieBasisCardEqDimStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.ShFam.Pad AlgebraicGeometry CategoryTheory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.lie_basis_card_eq_dim : ∀ (K : Type) [Field K] (P : ReciprocityTheory.ChartRestriction.G.Out.PolAV (ReciprocityTheory.ChartRestriction.G.Geo.Tor.Sp K)) (n : ℕ) (v : Fin n → (ReciprocityTheory.ChartRestriction.G.Geo.Tor.epsR K ⟶ P.A)), ReciprocityTheory.ChartRestriction.G.Geo.Tor.IsLieBasis v → P.g = n := by sorry
