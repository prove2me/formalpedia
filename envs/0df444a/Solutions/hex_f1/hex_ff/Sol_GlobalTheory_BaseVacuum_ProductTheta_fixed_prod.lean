-- Prove2me | solution 1 for GlobalTheory.BaseVacuum.ProductTheta.fixed_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T01:49:05.195631+00:00
-- url     : https://prove2.me/submissions/707462bd-ed2d-40c5-85bd-4c9535c8fac0

import Mathlib
import Definitions.hex_42.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkLat
import Definitions.hex_0c.hex_05.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementAlg
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_bd.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeIntertwinerProdOrthogonalBlocks
import Theorems.hex_7f.hex_ab.Thm_GlobalTheory_BaseVacuum_ProductTheta_alphaQ_prod
import Theorems.hex_d4.hex_57.Thm_GlobalTheory_BaseVacuum_ProductTheta_mem_stdLat_prod
import Theorems.hex_d4.hex_68.Thm_GlobalTheory_BaseVacuum_ProductTheta_heisenbergOperator_gaussianVacuum_prod_blocks
import Theorems.hex_ad.hex_71.Thm_GlobalTheory_BaseVacuum_ProductTheta_gaussianVacuum_prod_blocks

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.BaseVacuum
open Classical
open scoped BigOperators
open GlobalTheory GlobalTheory.BaseVacuum GlobalTheory.BaseVacuum.ProductTheta
variable (L : PeriodPair) {ι m : Type} [Fintype ι] [DecidableEq ι] [Fintype m] [DecidableEq m]
namespace GlobalTheory.BaseVacuum.ProductTheta
theorem _root_.solution (ω₀ : ℂ) (c' : ℝ)
    (hF : F0 L ω₀ m ∈ fixedBy (stdH L m) (alphaQ c' (stdH L m)) (stdLat L m)) :
    F0 L ω₀ (ι × m) ∈ fixedBy (stdH L (ι × m)) (alphaQ c' (stdH L (ι × m))) (stdLat L (ι × m)) := by
  change ∀ x ∈ stdLat L (ι × m), ∀ z, _ = _
  intro x hx z
  rw [alphaQ_prod, heisenbergOperator_gaussianVacuum_prod_blocks, ← Finset.prod_mul_distrib, gaussianVacuum_prod_blocks]
  have hx' := (mem_stdLat_prod L x).1 hx
  exact Finset.prod_congr rfl fun k _ => hF _ (hx' k) _
end GlobalTheory.BaseVacuum.ProductTheta
