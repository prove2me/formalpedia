-- Prove2me | Theorems.hex_3c.hex_fa.Thm_GlobalTheory_Ord2_grZero_of_grZero_dual1
-- name    : GlobalTheory.Ord2.grZero_of_grZero_dual1
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T18:48:06.953607+00:00
-- url     : https://prove2.me/theorems/3cfa6390-fbc9-5c76-acaf-0d35932962ef
-- title:
--   Ord2: gr Zero of gr Zero dual1
-- statement:
--   The Ord2 construction uses the gr Zero of gr Zero dual1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OrdinarySelmerVanishesOfDualVanishes.lean#L10-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OrdinarySelmerVanishesOfDualVanishes.lean#L10-L16

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_cd.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualSelmerClassesUnboundedOrderStatement
import Definitions.hex_5b.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DualSelmerUnboundedOrderNonzeroOrdinaryClassStatement
import Definitions.hex_7d.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OrdinarySelmerVanishesOfDualVanishes
import Theorems.hex_68.hex_c8.Thm_Formalism_L2_Th1_D_TranslateJetMomentLawAnyIdempotentLevel_dual1
import Theorems.hex_e2.hex_94.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_PH_dual1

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
open GlobalTheory GlobalTheory.Ord2

theorem GlobalTheory.Ord2.grZero_of_grZero_dual1 : GlobalTheory.Mem.LiteralAutomorphy.LitCoh → ∀ (l : ℕ) [Fact l.Prime] (Ω : Type) [Field Ω]
    [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (e : ℕ) (S : Finset Pl) (A : ValuationSubring Ω) (W : R2 Ω l),
    Nf e S A W → GrZero (dual1 W) A → GrZero W A := by sorry
