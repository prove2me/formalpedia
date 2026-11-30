-- Prove2me | solution 1 for GlobalTheory.Dec.IwKC.decomp_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:54:57.300712+00:00
-- url     : https://prove2.me/submissions/34174d57-f965-4073-91be-4174ba27b4c8

import Mathlib
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_02.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaDecompComplexifiedMaxCompact
import Theorems.hex_c0.hex_e3.Thm_GlobalTheory_Dec_IwKC_isUnit_iff_lo
import Theorems.hex_18.hex_ea.Thm_GlobalTheory_Dec_IwKC_chol_unique
import Theorems.hex_a1.hex_1e.Thm_GlobalTheory_Dec_IwKC_gram_unitary_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.Dec GlobalTheory.Dec.IwKC
variable {n : ℕ}
namespace GlobalTheory.Dec.IwKC
theorem _root_.solution {k k' b b' : Matrix (Fin n) (Fin n) ℂ} (hk : k ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hk' : k' ∈ Matrix.unitaryGroup (Fin n) ℂ) (hb : IsLo b) (hb' : IsLo b')
    (hp : ∀ i, 0 < b i i) (hp' : ∀ i, 0 < b' i i) (h : k * b = k' * b') : k = k' ∧ b = b' := by
  have hg : bᴴ * b = b'ᴴ * b' := by
    rw [← gram_unitary_mul hk, h, gram_unitary_mul hk']
  have hbb : b = b' := chol_unique hb hb' hp hp' hg
  subst hbb
  refine ⟨?_, rfl⟩
  have hu : IsUnit b.det :=
    (Matrix.isUnit_iff_isUnit_det b).mp ((isUnit_iff_lo hb).2 fun i => (hp i).ne')
  calc k = k * b * b⁻¹ := by rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
    _ = k' * b * b⁻¹ := by rw [h]
    _ = k' := by rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
end GlobalTheory.Dec.IwKC
