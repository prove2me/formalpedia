-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.IndEq.twO_gmap
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:29:23.720696+00:00
-- url     : https://prove2.me/submissions/15b3191e-9393-4950-867a-50588f183c77

import Mathlib
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_a4.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinAlgOfFinite
import Definitions.hex_75.hex_38.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ThetaMovedCosetIndicatorVacuumShape
import Definitions.hex_a1.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsLiftHalfLatticeRational
import Definitions.hex_d7.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GmapToAddSubgroup
import Theorems.hex_a9.hex_b9.Thm_GlobalTheory_Mem_Col2_IndEq_apply_mem_gmap
import Theorems.hex_bc.hex_a9.Thm_GlobalTheory_Mem_Col2_IndEq_apply_mem_locP
import Theorems.hex_55.hex_d1.Thm_GlobalTheory_MomT_ThShape_mem_twO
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
variable {E : Type} [Field E] [NumberField E] {W : Type} [AddCommGroup W] [Module E W] [Module (𝓞 E) W] [IsScalarTower (𝓞 E) E W]
theorem solution (φ : W ≃ₗ[E] W) (M : Submodule (𝓞 E) W) (c : ℕ) (e : HeightOneSpectrum (𝓞 E) → ℤ) :
    twist₂ (gmap φ M) c e = gmap φ (twist₂ M c e) := by
  ext y
  obtain ⟨x, rfl⟩ := φ.surjective y
  rw [apply_mem_gmap, ThShape.mem_twO, ThShape.mem_twO]
  exact forall_congr' fun Q => by rw [← map_smul, apply_mem_locP]
