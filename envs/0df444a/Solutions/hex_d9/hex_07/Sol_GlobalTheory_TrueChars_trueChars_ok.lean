-- Prove2me | solution 1 for GlobalTheory.TrueChars.trueChars_ok
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:00:18.93957+00:00
-- url     : https://prove2.me/submissions/f485c1b5-2331-4f7e-b6bf-7c2f22b04689

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_a9.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNatCongrOfAbsNormPrime
import Definitions.hex_43.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCharactersPrescribedValues
import Definitions.hex_f4.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalAdditiveCharApply
import Theorems.hex_fc.hex_56.Thm_GlobalTheory_TrueChars_omK_injective
import Theorems.hex_b1.hex_13.Thm_GlobalTheory_TrueChars_psiK_one
import Theorems.hex_e5.hex_39.Thm_GlobalTheory_TrueChars_red_same
import Theorems.hex_9d.hex_0c.Thm_GlobalTheory_TrueChars_local_additive_char_apply
import Theorems.hex_a9.hex_ef.Thm_GlobalTheory_TrueChars_chi_apply
import Theorems.hex_72.hex_62.Thm_GlobalTheory_BaseChars_eq_of_pow_eq
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Col
open Formalism.L2.Host (HChar atFin IsUnitAt)
noncomputable section
open GlobalTheory GlobalTheory.TrueChars
variable {X : Fields} {Pr : Primes X}
variable (hPr : Pr.Ok) {m : ℕ} (σ₀ : X.K →+* ℂ)
  (hr : ∀ (i : Fin 2) (z : ℂ), z ^ (Pr.g i * (Pr.g i - 1)) = 1 → ∃ y, σ₀ y = z)
  (om : ∀ i : Fin 2, (ZMod (Pr.g i))ˣ →* ℂˣ) (mu : Fin m → HChar X.E) (eta : HChar X.E) (xi0 : X.E)
namespace GlobalTheory.TrueChars
theorem _root_.solution (hX : X.Ok) (hom : ∀ i, Function.Injective (om i)) (hm : ∀ i, 2 * m < Pr.g i - 1)
    (hK : xi0 ∈ X.Kq) (hxi : XiUnitAt Pr.vGs xi0) : (trueChars hPr σ₀ hr om mu eta xi0).Ok := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro w h
    have hi := idx_mem w
    have := Fact.mk (hPr.g_prime (idx w))
    have h0 : resEquiv hPr hi (redP w.1 xi0) ≠ 0 := fun h0 =>
      (hxi w).2 ((resEquiv hPr hi).injective (by rw [h0, map_zero]))
    have h1 := local_additive_char_apply hPr σ₀ hr om mu eta xi0 w hi ((resEquiv hPr hi).symm (resEquiv hPr hi (redP w.1 xi0))⁻¹)
    rw [h, map_mul, RingEquiv.apply_symm_apply, mul_inv_cancel₀ h0] at h1
    exact psiK_one σ₀ _ _ h1.symm
  · intro w j j' h
    have hi := idx_mem w
    have hj := j.2
    have hj' := j'.2
    have hmi := hm (idx w)
    have h3 : 2 * (j.1 + 1) = 2 * (j'.1 + 1) := by
      refine GlobalTheory.BaseChars.eq_of_pow_eq (hPr.g_prime _) (omK_injective σ₀ (hPr.g_prime _) (hr _) (hom (idx w)))
        (by omega) (by omega) fun a => ?_
      rw [← chi_apply hPr σ₀ hr om mu eta xi0 w hi j (Units.map (resEquiv hPr hi).symm.toMonoidHom a) a
          ((resEquiv hPr hi).apply_symm_apply _),
        ← chi_apply hPr σ₀ hr om mu eta xi0 w hi j' (Units.map (resEquiv hPr hi).symm.toMonoidHom a) a
          ((resEquiv hPr hi).apply_symm_apply _)]
      exact DFunLike.congr_fun h _
    exact Fin.ext (by omega)
  · intro i w w' hi hi' j a x x' hx hx'
    rw [chi_apply hPr σ₀ hr om mu eta xi0 w hi j x (Units.map (resEquiv hPr hi).toMonoidHom x) rfl,
      chi_apply hPr σ₀ hr om mu eta xi0 w' hi' j x' (Units.map (resEquiv hPr hi).toMonoidHom x)]
    show resEquiv hPr hi' x' = resEquiv hPr hi x
    rw [hx, hx', map_intCast, map_intCast]
  · intro i w w' hi hi' a
    rw [local_additive_char_apply hPr σ₀ hr om mu eta xi0 w hi, local_additive_char_apply hPr σ₀ hr om mu eta xi0 w' hi', map_mul (resEquiv hPr hi), map_mul (resEquiv hPr hi'),
      map_intCast (resEquiv hPr hi), map_intCast (resEquiv hPr hi'),
      red_same hX hPr hi hi' (resEquiv hPr hi) (resEquiv hPr hi') hK (hxi w).1 (hxi w').1]
  · intro i
    refine ⟨omK σ₀ (hPr.g_prime i) (hr i) (om i), omK_injective _ _ _ (hom i), fun w hi j a x hx => ?_⟩
    have := Fact.mk (hPr.g_prime i)
    exact chi_apply hPr σ₀ hr om mu eta xi0 w hi j x a (by rw [hx, map_natCast, ZMod.natCast_zmod_val])
end GlobalTheory.TrueChars
