-- Prove2me | Theorems.hex_2c.hex_dc.Thm_GlobalTheory_CuspRep_Central_continuous_char
-- name    : GlobalTheory.CuspRep.Central.continuous_char
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:06:46.274932+00:00
-- url     : https://prove2.me/theorems/2cdc2813-6c19-526f-9fe7-1dea24828ad3
-- title:
--   Central: continuous char
-- statement:
--   The Central construction uses the continuous char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsHasCentChar.lean#L259-L289
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsHasCentChar.lean#L259-L289

import Mathlib
import Definitions.hex_67.hex_88.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsUnitaryOfCharIff
import Definitions.hex_33.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_QdetTopThreeOrders
import Definitions.hex_fd.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHasCentChar
import Theorems.hex_0e.hex_e6.Thm_GlobalTheory_CuspRep_RankOne_continuous_char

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

theorem GlobalTheory.CuspRep.Central.continuous_char (π : CuspSub E a) (ω : Ideles E →* ℂˣ) (h : ∀ z, ∀ ψ ∈ π.V, rs a z ψ = ((ω z : ℂˣ) : ℂ) • ψ) :
    Continuous ω := by sorry
