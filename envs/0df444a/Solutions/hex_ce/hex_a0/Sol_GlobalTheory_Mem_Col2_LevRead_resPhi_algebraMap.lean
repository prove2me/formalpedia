-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.LevRead.resPhi_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T18:05:30.269602+00:00
-- url     : https://prove2.me/submissions/7b6b9868-a7ff-44c0-a4f1-e75c727f7364

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_a8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLtOfMem
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_fc.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResidueEqZeroIff
import Theorems.hex_ba.hex_f5.Thm_GlobalTheory_Mem_Col2_LevRead_resPhi_eq_zero_iff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_7d.hex_35.Thm_GlobalTheory_Mem_Col2_valued_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 Formalism.UG Formalism.UG.P Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.LevRead
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {n : ℕ}
variable {v : HeightOneSpectrum (𝓞 F)} (φ : E ⊗[F] v.adicCompletion F →+* v.adicCompletion F)
  (hφ : ∀ a : v.adicCompletion F, φ ((1 : E) ⊗ₜ[F] a) = a)
include hφ
namespace GlobalTheory.Mem.Col2.LevRead
theorem _root_.solution (a : 𝓞 F) : resPhi φ (algebraMap (𝓞 F) (𝓞 E) a) = 0 ↔ a ∈ v.asIdeal := by
  have e : inclE (F := F) (v.adicCompletion F) ((algebraMap (𝓞 F) (𝓞 E) a : 𝓞 E) : E) =
      (1 : E) ⊗ₜ[F] algebraMap F (v.adicCompletion F) a := by
    show algebraMap F E a ⊗ₜ[F] 1 = _
    rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, ← Algebra.algebraMap_eq_smul_one]
  rw [resPhi_eq_zero_iff, e, hφ, valued_algebraMap]
  exact HeightOneSpectrum.valuation_lt_one_iff_mem _ _
end GlobalTheory.Mem.Col2.LevRead
