-- Prove2me | Theorems.hex_32.hex_d6.Thm_GlobalTheory_RootEx_Supp_exists_bd_subset
-- name    : GlobalTheory.RootEx.Supp.exists_bd_subset
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-24T19:28:25.932808+00:00
-- url     : https://prove2.me/theorems/32d66bec-bcd9-4846-9820-6bbd51d2f77f
-- title:
--   Supp: exists bd subset
-- statement:
--   The Supp construction uses the exists bd subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CharEqOneOfOpENeZero.lean#L64-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CharEqOneOfOpENeZero.lean#L64-L80

import Mathlib
import Definitions.hex_49.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SimpleSum
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_c5.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwasawaBlockTriangular
import Definitions.hex_e9.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CharEqOneOfOpENeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.RootEx
open scoped Topology
noncomputable section
open GlobalTheory GlobalTheory.RootEx GlobalTheory.RootEx.Supp
variable {k : Type} [Field k] [ValuativeRel k]
variable [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.RootEx.Supp.exists_bd_subset {ι κ : Type} [Fintype ι] [Fintype κ] (Λ : AddSubgroup (Matrix ι κ k))
    (hΛ : IsOpen (Λ : Set (Matrix ι κ k))) :
    ∃ u : kˣ, ∀ x, Bd (valuation k (u : k)) x → x ∈ Λ := by sorry
