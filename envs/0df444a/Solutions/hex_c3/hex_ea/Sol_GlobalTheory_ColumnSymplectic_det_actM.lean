-- Prove2me | solution 1 for GlobalTheory.ColumnSymplectic.det_actM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:23:52.840293+00:00
-- url     : https://prove2.me/submissions/c9170b41-a824-4d5a-8774-02c34739c8d8

import Mathlib
import Definitions.hex_8c.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IntMIffInt
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_12.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HMatMulVecPerCrd
import Definitions.hex_61.hex_59.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsSymplecticActionOfPeriodLatticeMap
import Definitions.hex_da.hex_54.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsRationalSymplecticUnitaryColumns
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.SW GlobalTheory.Phase
open scoped ComplexConjugate Classical Kronecker
open GlobalTheory GlobalTheory.ColumnSymplectic
variable {n g : ℕ}
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {X : Data E r}
  {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ} (idx : Fin g ≃ X.Ψ × Fin r)
namespace GlobalTheory.ColumnSymplectic
theorem _root_.solution (h : Matrix (Fin n) (Fin n) E) :
    (actM idx h).det = ∏ i, rowType X (idx i) h.det := by
  rw [actM, det_blockDiagonal]
  exact Finset.prod_congr rfl fun i _ => (RingHom.map_det _ _).symm
end GlobalTheory.ColumnSymplectic
