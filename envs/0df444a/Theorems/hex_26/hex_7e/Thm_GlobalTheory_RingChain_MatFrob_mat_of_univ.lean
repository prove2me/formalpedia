-- Prove2me | Theorems.hex_26.hex_7e.Thm_GlobalTheory_RingChain_MatFrob_mat_of_univ
-- name    : GlobalTheory.RingChain.MatFrob.mat_of_univ
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:31:36.539285+00:00
-- url     : https://prove2.me/theorems/267e744a-75f9-5e37-8544-e57ed5ce1ba0
-- title:
--   Mat Frob: mat of univ
-- statement:
--   The Mat Frob construction uses the mat of univ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMulAdd.lean#L142-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMulAdd.lean#L142-L219

import Mathlib
import Definitions.hex_d0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingRChain
import Definitions.hex_fd.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrob
import Definitions.hex_86.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMulAdd
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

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

theorem GlobalTheory.RingChain.MatFrob.mat_of_univ [Fact p.Prime] (k : ℕ) (R₁ : Matrix (Fin m) (Fin r) A) (R₂ : Matrix (Fin m₂) (Fin r₂) A)
    (ψ : ((Fin m → A) ⧸ LinearMap.range (Matrix.mulVecLin R₁)) →+ ((Fin m₂ → A) ⧸ LinearMap.range (Matrix.mulVecLin R₂)))
    (h : Univ A p (p ^ k) ψ) :
    ∃ (U : Matrix (Fin m₂) (Fin m) A) (V : Matrix (Fin m) (Fin m₂) A) (C₁ : Matrix (Fin r₂) (Fin m₂) A)
    (C₂ : Matrix (Fin r₂) (Fin r) A) (C₃ : Matrix (Fin r₂) (Fin m₂) A) (C₄ : Matrix (Fin r) (Fin r₂) A)
    (C₅ : Matrix (Fin m) (Fin r₂) A) (C₆ : Matrix (Fin r) (Fin m) A) (C₇ : Matrix (Fin m) (Fin m) A),
    R₂ * C₁ = (p : A) • (1 : Matrix (Fin m₂) (Fin m₂) A) ∧ R₂ * C₂ = U * R₁.map (· ^ p ^ k) ∧
    R₂ * C₃ = U * V - 1 ∧ R₁.map (· ^ p ^ k) * C₄ + (p : A) • C₅ = V * R₂ ∧
    R₁.map (· ^ p ^ k) * C₆ + (p : A) • C₇ = V * U - 1 ∧
      ∀ x, ψ (Submodule.Quotient.mk x) = Submodule.Quotient.mk (U *ᵥ fun i => x i ^ p ^ k) := by sorry
