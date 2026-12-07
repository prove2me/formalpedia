-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SphTheta.RowIwasawa.mRow_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:04:29.04309+00:00
-- url     : https://prove2.me/submissions/5dfc7cd4-cc95-401b-8d46-d8e6aba190c3

import Definitions.hex_df.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntInd
import Definitions.hex_1e.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerTemperedBoundDetOne
import Definitions.hex_98.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaCoordinatesBoundedRegion
import Definitions.hex_d9.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModulusEntryLeMRow
import Theorems.hex_f3.hex_3d.Thm_GlobalTheory_CompanionTheory_SphTheta_RowIwasawa_modulus_mRow
import Theorems.hex_2d.hex_f7.Thm_GroundTheory_LocalField_modulus_eq_zero
import Theorems.hex_b5.hex_fe.Thm_GroundTheory_LocalField_modulus_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.modulus_eq_zero
attribute [local simp] GroundTheory.LocalField.modulus_zero



set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 GlobalTheory.CompanionTheory.SphTheta
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SphTheta GlobalTheory.CompanionTheory.SphTheta.RowIwasawa
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace GlobalTheory.CompanionTheory.SphTheta.RowIwasawa
theorem _root_.solution (g : GL (Fin 2) F) : mRow g ≠ 0 := by
  intro h0
  have hm : max (modulus (g.val 1 0)) (modulus (g.val 1 1)) = 0 := by
    rw [← modulus_mRow, h0, modulus_zero]
  have hc : g.val 1 0 = 0 := modulus_eq_zero.1
    (le_antisymm (hm ▸ le_max_left _ _) zero_le')
  have hd : g.val 1 1 = 0 := modulus_eq_zero.1
    (le_antisymm (hm ▸ le_max_right _ _) zero_le')
  have hdet : (g.val).det ≠ 0 := (Matrix.GeneralLinearGroup.det g).ne_zero
  apply hdet
  rw [Matrix.det_fin_two, hc, hd]
  ring
end GlobalTheory.CompanionTheory.SphTheta.RowIwasawa
