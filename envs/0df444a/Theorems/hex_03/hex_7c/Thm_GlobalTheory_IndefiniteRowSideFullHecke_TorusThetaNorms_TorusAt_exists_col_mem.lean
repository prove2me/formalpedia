-- Prove2me | Theorems.hex_03.hex_7c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TorusThetaNorms_TorusAt_exists_col_mem
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.TorusThetaNorms.TorusAt.exists_col_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:01:42.156364+00:00
-- url     : https://prove2.me/theorems/037c5e55-c4da-4069-820a-d483b8e6a57d
-- title:
--   Torus At: exists col mem
-- statement:
--   The Torus At construction uses the exists col mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/PoincareCuspForms/TorusThetaNorms.lean#L97-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/PoincareCuspForms/TorusThetaNorms.lean#L97-L100

import Mathlib
import Definitions.hex_d7.hex_66.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GCauchyStatement
import Definitions.hex_b0.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_Signature
import Definitions.hex_48.hex_1a.Def_Development_AbelianVarietyTheory_BlockTheory_PoincareCuspForms_TorusThetaNorms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.TorusThetaNorms
open NumberField Complex ReciprocityTheory.ChartRestriction.G
open scoped ComplexConjugate
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
open GlobalTheory.IndefiniteRowSideFullHecke.TorusThetaNorms.TorusAt
variable {D : FD.Data E r} {w0 : 𝓞 E} {x : FD.Frame D.Ψ r} (T : TorusAt D w0 x)

theorem GlobalTheory.IndefiniteRowSideFullHecke.TorusThetaNorms.TorusAt.exists_col_mem (τ : D.Ψ) (i : Fin (T.X.dim τ.1)) : ∃ a : Fin r, (a : ℕ) = D.p0 + i := by sorry
