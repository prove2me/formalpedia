-- Prove2me | solution 1 for GlobalTheory.ThK.AdaptEv.prodVac_ext0
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-05T23:24:54.679637+00:00
-- url     : https://prove2.me/submissions/3b1f6613-abd7-4a06-9ffa-f5ee8d20f58d

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_59.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixExtendByZeroAdd
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.AdaptEv

theorem solution {κ ι κ₁ R : Type} [Zero R] (eq : κ ≃ ι ⊕ κ₁) (A : (ι → R) → ℂ) (φ : (κ₁ → R) → ℂ)
    (y : κ₁ → R) : prodVac eq A φ (ext0 eq y) = A 0 * φ y := by
  simp only [prodVac, ext0, Equiv.apply_symm_apply, Sum.elim_inl, Sum.elim_inr]; rfl
