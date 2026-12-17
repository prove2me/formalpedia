-- Prove2me | Theorems.hex_36.hex_80.Thm_GlobalTheory_RingChain_MatFrob_rel_semi
-- name    : GlobalTheory.RingChain.MatFrob.rel_semi
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:10:59.952014+00:00
-- url     : https://prove2.me/theorems/3680b55e-683b-5e4b-b69b-63494d68da9a
-- title:
--   Mat Frob: rel semi
-- statement:
--   The Mat Frob construction uses the rel semi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMulAdd.lean#L49-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMulAdd.lean#L49-L53

import Mathlib
import Definitions.hex_d0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingRChain
import Definitions.hex_fd.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrob
import Definitions.hex_86.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMulAdd
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory.RingChain GlobalTheory.PerfdLat GlobalTheory.RingChain.FrobLin Matrix
open scoped TensorProduct Pointwise
open GlobalTheory GlobalTheory.RingChain GlobalTheory.RingChain.MatFrob
variable {A : Type} [CommRing A] {p : ℕ} {m r m₂ r₂ : ℕ}

theorem GlobalTheory.RingChain.MatFrob.rel_semi {q : ℕ} {P : Type} [AddCommGroup P] [Module A P] (R : Matrix (Fin m) (Fin r) A)
    (τ : ((Fin m → A) ⧸ LinearMap.range (Matrix.mulVecLin R)) →+ P) (hτ : ∀ (a : A) x, τ (a • x) = a ^ q • τ x) (j : Fin r) :
    ∑ i, R i j ^ q • τ (Submodule.Quotient.mk (Pi.single i 1)) = 0 := by sorry
