-- Prove2me | Theorems.hex_32.hex_a4.Thm_GlobalTheory_Mem_Col2_frBe_move
-- name    : GlobalTheory.Mem.Col2.frBe_move
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:59:31.213726+00:00
-- url     : https://prove2.me/theorems/32a4ab45-3983-526f-9e9c-d732558c948c
-- title:
--   Col2: fr Be move
-- statement:
--   The Col2 construction uses the fr Be move property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/CardStabilizerForgetFr.lean#L86-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/CardStabilizerForgetFr.lean#L86-L93

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Definitions.hex_6a.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsDecorationExtensionAtPrimes
import Definitions.hex_5f.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSmulOfDecoEq
import Definitions.hex_c8.hex_19.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CardStabilizerForgetFr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.TopStep
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG Q : Finset (HeightOneSpectrum (𝓞 E))}

theorem GlobalTheory.Mem.Col2.frBe_move {P : HeightOneSpectrum (𝓞 E)} (γ f : Sp E n ≃ₗ[E] Sp E n) (c : GLint E n P) (x : Sp E n) :
    frBe P (γ * f * (c⁻¹).1) x = (redGL n P c).1.mulVec (frBe P f (γ.symm x)) := by sorry
