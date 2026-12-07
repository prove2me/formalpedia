-- Prove2me | Theorems.hex_1b.hex_75.Thm_GlobalTheory_FockInclAct_polIncl_raiB
-- name    : GlobalTheory.FockInclAct.polIncl_raiB
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:51:39.193039+00:00
-- url     : https://prove2.me/theorems/1b753e9f-df15-51d7-b8b2-c57d5ad18e5c
-- title:
--   Fock Incl Act: pol Incl rai B
-- statement:
--   The Fock Incl Act construction uses the pol Incl rai B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolynomialInclusionFockActionComm.lean#L37-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolynomialInclusionFockActionComm.lean#L37-L44

import Mathlib
import Definitions.hex_81.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IncMatTransposeConjTranspose
import Definitions.hex_14.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialInclusionFockActionComm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField Formalism.BasicNotions.TH GlobalTheory.RealLift GlobalTheory.FockIncl GlobalTheory.FockInclK
noncomputable section
open GlobalTheory GlobalTheory.FockInclAct
variable {P Q R S : ℕ} (r₀ : Fin (R + 1)) (s₀ : Fin (S + 1))

theorem GlobalTheory.FockInclAct.polIncl_raiB (a : Ix P Q) (c : Ix R S) (f : Pol P Q R S) :
    polIncl P Q r₀ s₀ (raiB (a, c) f) = raiB (a, skipIx r₀ s₀ c) (polIncl P Q r₀ s₀ f) := by sorry
