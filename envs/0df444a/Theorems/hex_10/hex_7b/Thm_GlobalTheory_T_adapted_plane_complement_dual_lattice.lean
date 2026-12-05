-- Prove2me | Theorems.hex_10.hex_7b.Thm_GlobalTheory_T_adapted_plane_complement_dual_lattice
-- name    : GlobalTheory.T.adapted_plane_complement_dual_lattice
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:23:53.457502+00:00
-- url     : https://prove2.me/theorems/107bdf47-0dbb-5788-a09e-627ac72c5d87
-- title:
--   T: adapted plane complement dual lattice
-- statement:
--   The T construction uses the adapted plane complement dual lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneComplementDualLatticeStatement.lean#L10-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneComplementDualLatticeStatement.lean#L10-L13

import Mathlib
import Definitions.hex_3e.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneComplementDualLattice
import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_0b.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneComplementDualLatticeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.adapted_plane_complement_dual_lattice : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E), B.IsGood σ → ∀ (n n₁ : ℕ) (W : Spc F E n) (W₁ : Spc F E n₁) (H : Plane E n n₁) (i₀ i₁ r s : ℕ),
    W.IsSkew σ B r s → H.IsAdapted σ B W W₁ i₀ i₁ → ∀ y, y ∈ W₁.L ↔ ∀ x ∈ W₁.L, ∀ o : 𝓞 E, IsIntegral ℤ (Algebra.trace ℚ E (o * form σ W₁.J y x)) := by sorry
