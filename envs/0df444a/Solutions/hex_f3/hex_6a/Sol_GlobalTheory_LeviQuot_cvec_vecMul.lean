-- Prove2me | solution 1 for GlobalTheory.LeviQuot.cvec_vecMul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:27:57.79753+00:00
-- url     : https://prove2.me/submissions/0d7443a1-a79a-4c01-86a7-ca98f992b1f9

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_4f.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeFinIntEq
import Definitions.hex_42.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTypeATripleStabilizer
import Theorems.hex_36.hex_ae.Thm_GlobalTheory_LeviQuot_form_eq_dot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.LeviQuot
open Matrix
variable {F E : Type} [Field F] [Field E] [Algebra F E] (σ : E →ₐ[F] E) {n b : ℕ}
namespace GlobalTheory.LeviQuot
theorem _root_.solution {J : Matrix (Fin n) (Fin n) E} {ι : Matrix (Fin n) (Fin b) E} {x : Fin n → E}
    (h : ∀ u, form σ J (ι *ᵥ u) x = 0) : cvec σ J x ᵥ* ι = 0 := by
  funext j
  have := h (Pi.single j 1)
  rw [form_eq_dot, dotProduct_mulVec, dotProduct_single, mul_one] at this
  exact this
end GlobalTheory.LeviQuot
