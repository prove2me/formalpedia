-- Prove2me | solution 1 for Formalism.MainNotions.ModuliIntegralCharts.H1.RoundingSumAlt.gap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T08:24:57.31951+00:00
-- url     : https://prove2.me/submissions/5a2e112e-e1a4-464a-ad33-a8adb035288f

import Definitions.hex_4d.hex_61.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FramedFamilyStatement
import Definitions.hex_ef.hex_78.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExistsRosatiGen
import Definitions.hex_46.hex_ae.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_BOfNsmulLeft
import Definitions.hex_de.hex_77.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_RoundingSum
import Theorems.hex_96.hex_1d.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_RoundingSumAlt_Q_add_zsmul
import Theorems.hex_17.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_QForm_Q_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.RoundingSumAlt
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm IsLocalRing
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] {ϖ : V}
  {D : DegData V (maximalIdeal V)} {Q : D.toPre.X → ℤ}
namespace Formalism.MainNotions.ModuliIntegralCharts.H1.RoundingSumAlt
theorem _root_.solution (hϖ : Irreducible ϖ) (hQ : IsQ D.toPre ϖ Q) (χ' : D.toPre.X) (f : D.toPre.X →+ D.toPre.X)
    (hmin : ∀ z, Q χ' ≤ Q (χ' + f z)) (hf : ∀ z, z ≠ 0 → f z ≠ 0) (k : ℕ) (hk : 2 ≤ k)
    (z : D.toPre.X) (hz : z ≠ 0) : Q χ' < Q (χ' + k • f z) := by
  have hw : f z ≠ 0 := hf z hz
  have hq := Q_pos (hϖ := hϖ) (D := D) (Q := Q) (hQ := hQ) hw
  have e := Q_add_zsmul hϖ hQ χ' (f z) (k : ℤ)
  have hk' : ((k : ℤ) • f z) = k • f z := by simp
  rw [hk'] at e
  have m1 := hmin z
  have m2 := hmin (-z)
  have e1 := Q_add_zsmul hϖ hQ χ' (f z) 1
  have e2 := Q_add_zsmul hϖ hQ χ' (f z) (-1)
  rw [one_zsmul] at e1
  rw [neg_one_zsmul] at e2
  rw [map_neg] at m2
  have hk2 : (2 : ℤ) ≤ k := by exact_mod_cast hk
  have A : 0 ≤ (k : ℤ) * (bOf D.toPre Q (f z) χ' + Q (f z)) := mul_nonneg (by linarith) (by linarith)
  have C : 0 < (k : ℤ) * ((k : ℤ) - 1) * Q (f z) := mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  rw [e]
  nlinarith [A, C]
end Formalism.MainNotions.ModuliIntegralCharts.H1.RoundingSumAlt
