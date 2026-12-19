-- Prove2me | Theorems.hex_10.hex_4c.Thm_GlobalTheory_Ord2_Upgrade_amitsur_d0_apply
-- name    : GlobalTheory.Ord2.Upgrade.amitsur_d0_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T17:53:20.208889+00:00
-- url     : https://prove2.me/theorems/104c10e0-3bd7-503f-9cb4-2df0bd6b8c9b
-- title:
--   Upgrade: amitsur d0 apply
-- statement:
--   The Upgrade construction uses the amitsur d0 apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OrdinarySelmerDualVanishesOfStrict.lean#L136-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OrdinarySelmerDualVanishesOfStrict.lean#L136-L137

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_e1.hex_88.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CohomologyInputsOfUnitary
import Definitions.hex_2f.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GreenbergOrdinaryOfVanishingOnCycloKernel
import Definitions.hex_51.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CupProductCoboundaryMod
import Definitions.hex_f3.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralTwoCocycleReciprocityTrivialAtLastPlaceStatement
import Definitions.hex_fb.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CupProductUnramifiedClassesVanishesStatement
import Definitions.hex_63.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisCocycleIntegralAfterScalingStatement
import Definitions.hex_6b.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CupProductDualTwistIsTwoCocycleUnramifiedStatement
import Definitions.hex_45.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LocalDualityCharacterOrthogonalClassesStatement
import Definitions.hex_0e.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OrdinarySelmerDualVanishesOfStrict
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_34.hex_f1.Thm_Formalism_MainNotions_Gaps_T0_SumDat_Ok_d0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.Ord2 GlobalTheory.Ord2.Upgrade
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.Ord2.Upgrade.amitsur_d0_apply (V : R2 Ω l) (v : Fin 2 → Qbar l) (s : G ℚ Ω) :
    d0 (Loc.colRep V) v s = mat V s *ᵥ v - v := by sorry
