-- Prove2me | Theorems.hex_34.hex_c8.Thm_GlobalTheory_CuspRep_Central_rs_exp
-- name    : GlobalTheory.CuspRep.Central.rs_exp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T08:25:15.902858+00:00
-- url     : https://prove2.me/theorems/34c88621-1bb1-5db7-a3f1-7c47913761e9
-- title:
--   Central: rs exp
-- statement:
--   The Central construction uses the rs exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsHasCentChar.lean#L139-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsHasCentChar.lean#L139-L160

import Mathlib
import Definitions.hex_67.hex_88.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsUnitaryOfCharIff
import Definitions.hex_33.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_QdetTopThreeOrders
import Definitions.hex_fd.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHasCentChar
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

theorem GlobalTheory.CuspRep.Central.rs_exp (z : Cinf E) (c : ℂ) (ψ : Sm E a) (h : lie E a (scL a z) ψ = c • ψ) :
    rs a (infId E (expU z)) ψ = Complex.exp c • ψ := by sorry
