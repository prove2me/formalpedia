-- Prove2me | Theorems.hex_1d.hex_15.Thm_GlobalTheory_Schubert_RelKill_esymm_add
-- name    : GlobalTheory.Schubert.RelKill.esymm_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:40:47.802083+00:00
-- url     : https://prove2.me/theorems/1d154ce9-04e7-5c41-ad06-06cc3accbdaf
-- title:
--   Rel Kill: esymm add
-- statement:
--   The Rel Kill construction uses the esymm add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FlagMapChernRootsX.lean#L32-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FlagMapChernRootsX.lean#L32-L36

import Mathlib
import Definitions.hex_a2.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SchubGamApply
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_01.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagMapChernRootsX
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.GoodMetric
open Classical
open GlobalTheory GlobalTheory.Schubert GlobalTheory.Schubert.RelKill
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.Schubert.RelKill.esymm_add {R : Type*} [CommSemiring R] (s t : Multiset R) (n : ℕ) :
    (s + t).esymm n = ∑ i ∈ Finset.range (n + 1), s.esymm i * t.esymm (n - i) := by sorry
