-- Prove2me | solution 1 for GlobalTheory.SW.DblAdm.mul_mem_tens
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T12:27:26.837481+00:00
-- url     : https://prove2.me/submissions/40967ba2-4fbb-4056-8611-3a47cb4f5dc1

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_ea.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledThetaTestFunctionSesquilinearHeisenbergStatement
import Definitions.hex_5b.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledVacuumEqHermitianCharacterStatement
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_62.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelTestFunctionFiniteSumEquivariantStatement
import Definitions.hex_ec.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeVacuaExistUnique
import Definitions.hex_3c.hex_53.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AdmissibleDoubledHermitianThetaFamily
import Theorems.hex_76.hex_12.Thm_GlobalTheory_SW_TensLat_pure_mem
import Theorems.hex_51.hex_13.Thm_GlobalTheory_SW_TensLat_tens_le
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.DblAdm
variable {E : Type} [Field E] [NumberField E] {n r : ℕ}
namespace GlobalTheory.SW.DblAdm
theorem _root_.solution {Λ Λ' : Lt E n} {K : Lt E r} {h : Matrix (Fin n) (Fin n) E}
    (H : ∀ v ∈ Λ, h *ᵥ v ∈ Λ') {y : Matrix (Fin n) (Fin r) E} (hy : y ∈ tens Λ K) :
    h * y ∈ tens Λ' K :=
  TensLat.tens_le (H := (tens Λ' K).comap (AddMonoidHom.mk' (fun y => h * y) (Matrix.mul_add h)))
    (fun v hv u hu => by
      change h * vecMulVec v u ∈ tens Λ' K
      rw [Matrix.mul_vecMulVec]
      exact TensLat.pure_mem (H v hv) hu) hy
end GlobalTheory.SW.DblAdm
