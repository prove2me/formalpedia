-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.IndEq.pullV_emb
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:27:05.355395+00:00
-- url     : https://prove2.me/submissions/c9b1fe29-0260-4619-89e6-0957dc3e5832

import Mathlib
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_a4.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinAlgOfFinite
import Definitions.hex_75.hex_38.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ThetaMovedCosetIndicatorVacuumShape
import Definitions.hex_a1.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsLiftHalfLatticeRational
import Definitions.hex_d7.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GmapToAddSubgroup
import Theorems.hex_b2.hex_43.Thm_GlobalTheory_Mem_Col2_IndEq_conjH_apply
import Theorems.hex_71.hex_cd.Thm_GlobalTheory_Mem_Col2_IndEq_emb_eq
import Theorems.hex_d5.hex_1a.Thm_GlobalTheory_Mem_Col2_IndEq_pullV_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable GlobalTheory.MomT GlobalTheory.Mem.Col2.JetEx GlobalTheory.MomT.ThShape
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.IndEq
variable {X : Fields} (A : Amb X) {a b : ℕ}
theorem solution (γ : Sp X.E a ≃ₗ[X.E] Sp X.E a) (γ' : Sp X.E b ≃ₗ[X.E] Sp X.E b) (x : HomE X.E a b) :
    A.pullV a b γ γ' (emb A (conjH γ γ' x)) = emb A x := by
  funext τ
  apply Matrix.of.injective
  rw [pullV_eq, emb_eq, emb_eq, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.map_mul, ← Matrix.map_mul, ← LinearMap.toMatrix'_comp,
    ← LinearMap.toMatrix'_comp]
  congr 3
  ext
  simp [conjH_apply]
