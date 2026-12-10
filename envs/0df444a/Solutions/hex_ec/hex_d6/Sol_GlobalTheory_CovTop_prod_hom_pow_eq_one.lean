-- Prove2me | solution 1 for GlobalTheory.CovTop.prod_hom_pow_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T11:20:04.694696+00:00
-- url     : https://prove2.me/submissions/ee510455-5e2d-48ce-bda2-9b413683540d

import Mathlib
import Definitions.hex_8c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CovolXOfCovol
import Definitions.hex_c5.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowCharacterTimesInverseUnitary
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_1b.hex_38.Thm_GlobalTheory_SymLiftMul_prod_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
noncomputable section
open GlobalTheory GlobalTheory.CovTop
open Formalism.L2.DIV
namespace GlobalTheory.CovTop
theorem _root_.solution {H M ι : Type} [Group H] [CommMonoid M] (s : Finset ι) (f : ι → H →* M) (N : ℕ)
    (h : ∀ i x, f i x ^ N = 1) (x : H) : (∏ i ∈ s, f i) x ^ N = 1 := by
  rw [MonoidHom.finset_prod_apply, ← Finset.prod_pow]
  exact Finset.prod_eq_one fun i _ => h i x
end GlobalTheory.CovTop
