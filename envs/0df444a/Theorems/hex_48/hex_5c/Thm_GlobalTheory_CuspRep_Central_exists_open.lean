-- Prove2me | Theorems.hex_48.hex_5c.Thm_GlobalTheory_CuspRep_Central_exists_open
-- name    : GlobalTheory.CuspRep.Central.exists_open
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T08:14:23.27109+00:00
-- url     : https://prove2.me/theorems/485cb76f-598c-54da-8948-b17d83595351
-- title:
--   Central: exists open
-- statement:
--   The Central construction uses the exists open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsHasCentChar.lean#L207-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsHasCentChar.lean#L207-L219

import Mathlib
import Definitions.hex_67.hex_88.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsUnitaryOfCharIff
import Definitions.hex_33.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_QdetTopThreeOrders
import Definitions.hex_fd.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHasCentChar
import Theorems.hex_2a.hex_e0.Thm_GlobalTheory_CuspRep_RankOne_exists_open

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.Central
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.CuspRep.Central.exists_open (π : CuspSub E a) : ∃ U : Subgroup (Af E)ˣ, IsOpen (U : Set (Af E)ˣ) ∧
    ∀ k ∈ U, ∀ ψ ∈ π.V, rs a (finId E k) ψ = ψ := by sorry
