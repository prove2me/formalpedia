-- Prove2me | Theorems.hex_0b.hex_b7.Thm_GlobalTheory_PDivGroup_idempotent_split
-- name    : GlobalTheory.PDivGroup.idempotent_split
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T04:46:26.6706+00:00
-- url     : https://prove2.me/theorems/0bb78bf7-7977-547b-bb09-f93918bc6797
-- title:
--   PDiv Group: idempotent split
-- statement:
--   The PDiv Group construction uses the idempotent split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PDivGroupIdempotentSplitField.lean#L18-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PDivGroupIdempotentSplitField.lean#L18-L41

import Mathlib
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_91.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerAppEqBialgHomKernelIdealOfIdempotents
import Definitions.hex_3f.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerIdealFinrankEqPowOfIdempotent
import Definitions.hex_08.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCocommOfSurjective
import Definitions.hex_ad.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorClosedImmersion
import Definitions.hex_9a.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivGroupIdempotentSplitField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup
set_option autoImplicit false
noncomputable section
open GlobalTheory
open GlobalTheory.PDivGroup

theorem GlobalTheory.PDivGroup.idempotent_split (p : ℕ) [Fact p.Prime] (k : Type) [Field k] (G : PDivGroup p k)
    (u v : G ⟶ G) (huv : u + v = 𝟙 G) (h1 : u ≫ v = 0) (h2 : v ≫ u = 0) :
    ∃ (K : PDivGroup p k) (i : K ⟶ G) (q : G ⟶ K), i ≫ q = 𝟙 K ∧ q ≫ i = v ∧
      ∀ n : ℕ, Function.Surjective (i.app n) ∧ RingHom.ker (i.app n) = kerIdeal (u.app n) := by sorry
