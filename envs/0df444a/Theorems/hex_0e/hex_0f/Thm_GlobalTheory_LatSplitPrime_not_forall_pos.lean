-- Prove2me | Theorems.hex_0e.hex_0f.Thm_GlobalTheory_LatSplitPrime_not_forall_pos
-- name    : GlobalTheory.LatSplitPrime.not_forall_pos
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:44:08.080898+00:00
-- url     : https://prove2.me/theorems/0e0f3249-c1a1-4481-b7eb-b1c91c68ce53
-- title:
--   Lat Split Prime: not forall pos
-- statement:
--   The Lat Split Prime construction uses the not forall pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLatticeSplitIndexPrimeTo.lean#L126-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLatticeSplitIndexPrimeTo.lean#L126-L159

import Mathlib
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_da.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnFree
import Definitions.hex_bf.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HermitianFormsSameSignatureSameSpace
import Definitions.hex_4b.hex_13.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SignatureHermitianModelOfDatum
import Definitions.hex_fd.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeSplitIndexPrimeTo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.HermModel
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.LatSplitPrime
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem GlobalTheory.LatSplitPrime.not_forall_pos : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r p : ℕ) (G : Matrix (Fin r) (Fin r) E) (τ : E →+* ℂ) (Q : Matrix (Fin r) (Fin r) ℂ), Q.det ≠ 0 → (FD.gram τ G Q = Matrix.diagonal fun a : Fin r => ((FD.sgn p (a : ℕ) : ℝ) : ℂ)) → ∀ v : Fin (p + 1) → Fin r → E, (∀ i j, i ≠ j → FD.herm G (v i) (v j) = 0) → ¬ ∀ i, 0 < (τ (FD.herm G (v i) (v i))).re := by sorry
