-- Prove2me | Theorems.hex_2e.hex_78.Thm_GlobalTheory_T_adapted_plane_basis_change_matrix
-- name    : GlobalTheory.T.adapted_plane_basis_change_matrix
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T06:39:56.290322+00:00
-- url     : https://prove2.me/theorems/2e78c5a4-aa2d-5f63-8142-d8d37e9eb6dc
-- title:
--   T: adapted plane basis change matrix
-- statement:
--   The T construction uses the adapted plane basis change matrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneBasisChangeMatrixStatement.lean#L13-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneBasisChangeMatrixStatement.lean#L13-L18

import Mathlib
import Definitions.hex_b1.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneBasisChangeMatrix
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_07.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaneZeroInsertionLinearApply
import Definitions.hex_2e.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalDarbouxHermitianTensorAdeles
import Definitions.hex_b2.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneBasisChangeMatrixStatement
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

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

theorem GlobalTheory.T.adapted_plane_basis_change_matrix : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E) (d₁ r' s' i₀ i₁ : ℕ) (W : Spc F E (d₁ + 2)) (W₁ : Spc F E d₁) (H' : Plane E (d₁ + 2) d₁)
    (Q : Matrix (Fin (d₁ + 2)) (Fin (d₁ + 2)) E), W.IsSkew σ B r' s' → H'.IsAdapted σ B W W₁ i₀ i₁ →
    (∀ r a, Q r (Fin.castAdd 2 a) = H'.ι r a) → (∀ r, Q r (Fin.natAdd d₁ 0) = H'.x r) →
    (∀ r, Q r (Fin.natAdd d₁ 1) = H'.y r) → Q.det ≠ 0 := by sorry
