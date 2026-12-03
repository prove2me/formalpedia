-- Prove2me | Theorems.hex_30.hex_2e.Thm_GlobalTheory_EtC_GmStep_finite_sh_acyclic_twists
-- name    : GlobalTheory.EtC.GmStep.finite_sh_acyclic_twists
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T00:32:20.179785+00:00
-- url     : https://prove2.me/theorems/302e2d2b-c7af-5d78-bc10-79b3773cb29e
-- title:
--   Gm Step: finite sh acyclic twists
-- statement:
--   The Gm Step construction uses the finite sh acyclic twists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteStrictlyHenselianTateTwistAcyclic.lean#L10-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteStrictlyHenselianTateTwistAcyclic.lean#L10-L17

import Mathlib
import Definitions.hex_39.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentVarUnit
import Definitions.hex_a1.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentMapIsIntegral
import Definitions.hex_c6.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AcycFOfPiSh
import Definitions.hex_97.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSepClosedResidueFieldOfModuleFinite
import Definitions.hex_ba.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteStrictlyHenselianTateTwistAcyclic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite Simplicial GlobalTheory.EtC GlobalTheory.EtC.GmStep
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.GmStep

theorem GlobalTheory.EtC.GmStep.finite_sh_acyclic_twists : ∀ (q : ℕ) [NeZero q] (A : Type) [CommRing A], SH A → IsUnit (q : A) → ∀ (T : Type) [CommRing T] [Algebra A T],
  Module.Finite A T → ∀ s i : ℤ, 0 < s → Subsingleton (Ht q (sp T) s i) := by sorry
