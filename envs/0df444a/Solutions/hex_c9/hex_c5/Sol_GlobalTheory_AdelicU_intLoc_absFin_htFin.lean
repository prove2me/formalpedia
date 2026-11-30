-- Prove2me | solution 1 for GlobalTheory.AdelicU.intLoc_absFin_htFin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:47:16.788246+00:00
-- url     : https://prove2.me/submissions/adb2024d-4f41-4d06-9ad0-835e2383084c

import Mathlib
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_d7.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemStabLocStdLatticeIffHtFinEqOne
import Theorems.hex_20.hex_81.Thm_GlobalTheory_AdelicU_mem_intLoc_iff_absFin_le_one
import Theorems.hex_d3.hex_88.Thm_GlobalTheory_AdelicU_absFin_eq_zero_iff
import Theorems.hex_46.hex_87.Thm_GlobalTheory_AdelicU_mem_stabLoc_stdLattice_iff_htFin_eq_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdelicU
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.AdelicU
theorem _root_.solution (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (v : HeightOneSpectrum (𝓞 F)) :
    (∀ y : Fv F v ⊗[F] E, y ∈ intLoc F E v ↔ absFin F v y ≤ 1) ∧
    (∀ y : Fv F v ⊗[F] E, absFin F v y = 0 ↔ y = 0) ∧
    ∀ g : GLoc σ J v, g ∈ stabLoc σ J (stdLattice E n) v ↔ htFin F v (matHom _ σ J g) = 1 :=
  ⟨fun _ => mem_intLoc_iff_absFin_le_one, fun _ => absFin_eq_zero_iff,
    fun _ => mem_stabLoc_stdLattice_iff_htFin_eq_one⟩
end GlobalTheory.AdelicU
