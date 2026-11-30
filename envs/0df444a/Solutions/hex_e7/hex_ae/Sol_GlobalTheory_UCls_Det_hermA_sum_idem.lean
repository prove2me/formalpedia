-- Prove2me | solution 1 for GlobalTheory.UCls.Det.hermA_sum_idem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:28:43.729926+00:00
-- url     : https://prove2.me/submissions/86268527-c321-4d33-8311-1614cfb946f4

import Mathlib
import Definitions.hex_a1.hex_a7.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DefiniteBound
import Definitions.hex_fa.hex_54.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_SmulBasisMemHatIff
import Definitions.hex_83.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ZeroMemLatOf
import Definitions.hex_dc.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisAutMemAdelicCompletionIntegral
import Theorems.hex_29.hex_36.Thm_GlobalTheory_UCls_Det_hermA_add_left
import Theorems.hex_9a.hex_f9.Thm_GlobalTheory_UCls_Det_hermA_add_right
import Theorems.hex_b0.hex_66.Thm_GlobalTheory_UCls_Det_hermA_tmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.AdLat GlobalTheory.UCls ReciprocityTheory.ChartRestriction.G.FD
open scoped TensorProduct nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.UCls GlobalTheory.UCls.Det
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {n : ℕ}
namespace GlobalTheory.UCls.Det
theorem _root_.solution (c : E ≃ₐ[F] E) (G : Matrix (Fin n) (Fin n) E) {T : Type} [Fintype T] [DecidableEq T]
    (ε : T → FiniteAdeleRing (𝓞 F) F) (hε : ∀ m m', ε m * ε m' = if m = m' then ε m else 0)
    (x : T → Fin n → E) (N : T → F) (hx : ∀ m, algebraMap F E (N m) = ∑ a, ∑ b, x m a * G a b * c (x m b)) :
    hermA c G (∑ m, fun j => ε m ⊗ₜ x m j) (∑ m, fun j => ε m ⊗ₜ x m j)
      = (∑ m, ε m * algebraMap F _ (N m)) ⊗ₜ 1 := by
  have hl : ∀ (f : T → Fin n → RA F E) z, hermA c G (∑ m, f m) z = ∑ m, hermA c G (f m) z := fun f z =>
    map_sum (AddMonoidHom.mk' (fun x => hermA c G x z) fun a b => hermA_add_left c G a b z) _ _
  have hr : ∀ (f : T → Fin n → RA F E) z, hermA c G z (∑ m, f m) = ∑ m, hermA c G z (f m) := fun f z =>
    map_sum (AddMonoidHom.mk' (fun x => hermA c G z x) fun a b => hermA_add_right c G z a b) _ _
  rw [hl, TensorProduct.sum_tmul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [hr, Finset.sum_eq_single m]
  · rw [hermA_tmul, hε, if_pos rfl, ← hx, mul_comm, ← Algebra.smul_def,
      TensorProduct.smul_tmul, Algebra.algebraMap_eq_smul_one]
  · intro m' _ hm
    rw [hermA_tmul, hε, if_neg hm.symm, TensorProduct.zero_tmul]
  · simp
end GlobalTheory.UCls.Det
