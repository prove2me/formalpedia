-- Prove2me | Theorems.hex_35.hex_78.Thm_GlobalTheory_T_hyperbolic_basis_matrix_gram
-- name    : GlobalTheory.T.hyperbolic_basis_matrix_gram
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:13:34.831186+00:00
-- url     : https://prove2.me/theorems/3578707a-ce13-57af-89b0-b448828a4f64
-- title:
--   T: hyperbolic basis matrix gram
-- statement:
--   The T construction uses the hyperbolic basis matrix gram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HyperbolicBasisMatrixGramStatement.lean#L13-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HyperbolicBasisMatrixGramStatement.lean#L13-L24

import Mathlib
import Definitions.hex_20.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicBasisMatrixGram
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_07.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaneZeroInsertionLinearApply
import Definitions.hex_2e.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalDarbouxHermitianTensorAdeles
import Definitions.hex_c4.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicBasisMatrixGramStatement
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.PlaneEv
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.hyperbolic_basis_matrix_gram : ∀ {F E : Type} [Field F] [Field E] [Algebra F E] (σ : E →ₐ[F] E) (d₁ : ℕ)
    (J : Matrix (Fin (d₁ + 2)) (Fin (d₁ + 2)) E) (J₁ : Matrix (Fin d₁) (Fin d₁) E) (x y : Fin (d₁ + 2) → E)
    (ι : Matrix (Fin (d₁ + 2)) (Fin d₁) E) (Q : Matrix (Fin (d₁ + 2)) (Fin (d₁ + 2)) E),
    (∀ a, σ (σ a) = a) → (∀ i j, σ (J j i) = -J i j) → form σ J x x = 0 → form σ J y y = 0 → form σ J x y = 1 →
    (∀ u, form σ J (ι *ᵥ u) x = 0 ∧ form σ J (ι *ᵥ u) y = 0) → ιᵀ * J * ι.map σ = J₁ →
    (∀ r a, Q r (Fin.castAdd 2 a) = ι r a) → (∀ r, Q r (Fin.natAdd d₁ 0) = x r) → (∀ r, Q r (Fin.natAdd d₁ 1) = y r) →
    (∀ a a', (Qᵀ * J * Q.map σ) (Fin.castAdd 2 a) (Fin.castAdd 2 a') = J₁ a a') ∧
      (∀ a t, (Qᵀ * J * Q.map σ) (Fin.castAdd 2 a) (Fin.natAdd d₁ t) = 0) ∧
      (∀ t a, (Qᵀ * J * Q.map σ) (Fin.natAdd d₁ t) (Fin.castAdd 2 a) = 0) ∧
      (Qᵀ * J * Q.map σ) (Fin.natAdd d₁ 0) (Fin.natAdd d₁ 0) = 0 ∧ (Qᵀ * J * Q.map σ) (Fin.natAdd d₁ 1) (Fin.natAdd d₁ 1) = 0 ∧
      (Qᵀ * J * Q.map σ) (Fin.natAdd d₁ 0) (Fin.natAdd d₁ 1) = 1 ∧ (Qᵀ * J * Q.map σ) (Fin.natAdd d₁ 1) (Fin.natAdd d₁ 0) = -1 := by sorry
