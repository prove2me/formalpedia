-- Prove2me | Theorems.hex_47.hex_7b.Thm_GlobalTheory_T_isRegular_fibre_of_jacobian_derivations
-- name    : GlobalTheory.T.isRegular_fibre_of_jacobian_derivations
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T14:21:03.550516+00:00
-- url     : https://prove2.me/theorems/477b5ca6-e751-51c7-9649-2779fad552df
-- title:
--   T: is Regular fibre of jacobian derivations
-- statement:
--   The T construction uses the is Regular fibre of jacobian derivations property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsRegularFibreOfJacobianDerivationsStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsRegularFibreOfJacobianDerivationsStatement.lean#L6-L7

import Mathlib
import Definitions.hex_93.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegularFibreOfJacobianDerivations
import Mathlib
import Definitions.hex_12.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegularFibreOfJacobianDerivationsStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isRegular_fibre_of_jacobian_derivations : ∀ (S T K : Type) [CommRing S] [CommRing T] [Algebra S T] [IsRegularRing T] [Field K] [Algebra S K] (Q : Ideal S), RingHom.ker (algebraMap S K) = Q → (∀ y : K, ∃ a b : S, b ∉ Q ∧ y * algebraMap S K b = algebraMap S K a) → ∀ (h : ℕ) (f : Fin h → S) (g : S) (d : Fin h → Derivation ℤ S S) (D : Fin h → Derivation ℤ T T), (∀ i x, D i (algebraMap S T x) = algebraMap S T (d i x)) → g ∉ Q → (∀ j, f j ∈ Q) → (∀ x ∈ Q, g * x ∈ Ideal.span (Set.range f)) → (Matrix.of fun i j => d i (f j)).det ∉ Q → IsRegularRing (T ⊗[S] K) := by sorry
