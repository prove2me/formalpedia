-- Prove2me | Theorems.hex_47.hex_d0.Thm_GlobalTheory_LambdaValuationPowers_HTCoUniq_exists_pow_le
-- name    : GlobalTheory.LambdaValuationPowers.HTCoUniq.exists_pow_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T17:30:40.066922+00:00
-- url     : https://prove2.me/theorems/47d03925-a452-50ba-9948-2269d8cc8cb3
-- title:
--   HTCo Uniq: exists pow le
-- statement:
--   The HTCo Uniq construction uses the exists pow le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/UniqTrue.lean#L43-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/UniqTrue.lean#L43-L45

import Mathlib
import Definitions.hex_c5.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsEqSubOfMemCob
import Definitions.hex_56.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexStabilizer
import Definitions.hex_c2.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFixedCongrAxLemmaOddPrimeStatement
import Definitions.hex_5e.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TateDiscreteInertiaKummerCoboundaryBoundStatement
import Definitions.hex_a7.hex_cb.Def_ReciprocityTheory_NeutralLocalFields_LocalFieldComparison_LocalFieldAutomorphisms_ExistsApplyEqOfMemDec
import Definitions.hex_95.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UniqTrue
import Theorems.hex_e4.hex_9b.Thm_PI_StrongApproxE_DedekindLFunctions_exists_pow_le
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
noncomputable section
open GlobalTheory GlobalTheory.LambdaValuationPowers GlobalTheory.LambdaValuationPowers.HTCoUniq
variable {K : Type} [NormedField K] [IsUltrametricDist K]
omit [IsUltrametricDist K]

theorem GlobalTheory.LambdaValuationPowers.HTCoUniq.exists_pow_le {p : K} (hp : ‖p‖ < 1) {u : K} (hu : u ≠ 0) : ∃ a : ℕ, ‖p ^ a‖ ≤ ‖u‖ := by sorry
