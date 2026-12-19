-- Prove2me | Theorems.hex_30.hex_8c.Thm_GlobalTheory_T_ordinarySelmer_dual_vanishes_of_strict
-- name    : GlobalTheory.T.ordinarySelmer_dual_vanishes_of_strict
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T17:58:10.093892+00:00
-- url     : https://prove2.me/theorems/308c9d0a-9e36-5212-b5f1-76d9036315a4
-- title:
--   T: ordinary Selmer dual vanishes of strict
-- statement:
--   The T construction uses the ordinary Selmer dual vanishes of strict property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OrdinarySelmerDualVanishesOfStrictStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OrdinarySelmerDualVanishesOfStrictStatement.lean#L7-L8

import Mathlib
import Definitions.hex_0e.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OrdinarySelmerDualVanishesOfStrict
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_51.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OrdinarySelmerDualVanishesOfStrictStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.ordinarySelmer_dual_vanishes_of_strict : GlobalTheory.Mem.LiteralAutomorphy.LitCoh → ∀ (l : ℕ) [Fact l.Prime] (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (e : ℕ) (S : Finset Pl) (A : ValuationSubring Ω) (W : R2 Ω l), Nf e S A W → ES W A → StrZero (dual1 W) A → GrZero (dual1 W) A := by sorry
