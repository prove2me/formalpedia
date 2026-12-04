-- Prove2me | solution 1 for GlobalTheory.MemN.exists_nonneg_shaOK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T05:53:13.256501+00:00
-- url     : https://prove2.me/submissions/b6cd63e3-1628-4ed8-a60d-18555dfc820e

import Mathlib
import Definitions.hex_e6.hex_50.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GoodChi
import Definitions.hex_70.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodTupleConditionOfIdempotentZero
import Definitions.hex_9b.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNonnegShaOK
import Theorems.hex_6a.hex_9f.Thm_GlobalTheory_MemN_shaOK_shaTrue

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MemN
open Formalism.BasicNotions GlobalTheory.Mem GlobalTheory.MemN NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
namespace GlobalTheory.MemN
theorem _root_.solution : ∀ B : Pre, ∃ s : ℕ → ℕ → ℚ, (∀ p e, 0 ≤ s p e) ∧ ShaOK B s :=
  fun B => ⟨GaloisStage.shaTrue B.host, GaloisStage.shaTrue_nonneg B.host, shaOK_shaTrue B⟩
end GlobalTheory.MemN
