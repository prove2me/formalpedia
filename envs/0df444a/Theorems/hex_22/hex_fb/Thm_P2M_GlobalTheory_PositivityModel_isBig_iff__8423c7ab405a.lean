-- Prove2me | Theorems.hex_22.hex_fb.Thm_P2M_GlobalTheory_PositivityModel_isBig_iff__8423c7ab405a
-- name    : P2M_GlobalTheory_PositivityModel_isBig_iff__8423c7ab405a
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T07:27:09.468021+00:00
-- url     : https://prove2.me/theorems/22fb685d-ac44-5862-ab9b-922d47f5085e
-- title:
--   P2 M Global Theory Positivity Model is Big iff  8423c7ab405a: P2 M Global Theory Positivity Model is Big iff  8423c7ab405a
-- statement:
--   The P2 M Global Theory Positivity Model is Big iff  8423c7ab405a construction uses the P2 M Global Theory Positivity Model is Big iff  8423c7ab405a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NotHasNonzeroSecOfIsEmpty.lean#L104-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NotHasNonzeroSecOfIsEmpty.lean#L104-L115

import Mathlib
import Definitions.hex_fc.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineBundleGlobalSectionsDimCongrPicardClass
import Definitions.hex_47.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotHasNonzeroSecOfIsEmpty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.QCoh GlobalTheory.CechPic
open GlobalTheory GlobalTheory.PositivityModel
variable {k : Type} [Field k] {X : Scheme.{0}} [Algebra k Γ(X, ⊤)] {H L N A : LB X}
open ProjSpace
variable (k) (D : ℕ)

theorem P2M_GlobalTheory_PositivityModel_isBig_iff__8423c7ab405a (n : ℤ) : IsBig k (lbZPow (O1 k (D + 1)) n) ↔ 0 < n := by sorry

alias «GlobalTheory».«PositivityModel».«isBig_iff'» := P2M_GlobalTheory_PositivityModel_isBig_iff__8423c7ab405a
