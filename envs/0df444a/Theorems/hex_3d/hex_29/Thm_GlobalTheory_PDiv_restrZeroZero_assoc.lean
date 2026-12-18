-- Prove2me | Theorems.hex_3d.hex_29.Thm_GlobalTheory_PDiv_restrZeroZero_assoc
-- name    : GlobalTheory.PDiv.restrZeroZero_assoc
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-17T23:17:39.587361+00:00
-- url     : https://prove2.me/theorems/3d290c66-e518-56a0-ab50-36624050baeb
-- title:
--   PDiv: restr Zero Zero assoc
-- statement:
--   The PDiv construction uses the restr Zero Zero assoc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RigidifiedExtensionPullbackAddAndPrimeSmulId.lean#L34-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RigidifiedExtensionPullbackAddAndPrimeSmulId.lean#L34-L42

import Mathlib
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_36.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowFinrankCotangentLeFinrankFrobeniusKernelQuoti
import Definitions.hex_0e.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidifiedExtensionPullbackAddAndPrimeSmulId
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup
noncomputable section
open GlobalTheory GlobalTheory.PDiv
variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B] [Bialgebra R A] [Bialgebra R B]

theorem GlobalTheory.PDiv.restrZeroZero_assoc (u : A ⊗[R] A) (b : A) :
    restrZeroZero R A (TensorProduct.assoc R A A A (u ⊗ₜ b)) =
      counit (R := R) (restrZeroLeft R A u) • b := by sorry
