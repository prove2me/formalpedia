-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.UnfoldingAlt.TrGauge.tr_dg_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:06:12.693124+00:00
-- url     : https://prove2.me/submissions/6141b8fa-0d6c-46f0-97e1-ef1d9ef2980f

import Mathlib
import Definitions.hex_1d.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TransposeInvProperties
import Definitions.hex_a2.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MaxCompactTransposeInvWeyl
import Definitions.hex_8f.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerTransformProperties
import Definitions.hex_77.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CstD
import Definitions.hex_d4.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerGL3AdelicDecay
import Theorems.hex_1f.hex_31.Thm_GlobalTheory_CompanionTheory_UnfoldingAlt_TrGauge_ti_dg
import Theorems.hex_81.hex_f6.Thm_GlobalTheory_CompanionTheory_UnfoldingAlt_TrGauge_dg_mul
import Theorems.hex_77.hex_08.Thm_GlobalTheory_CompanionTheory_UnfoldingAlt_TrGauge_c_mul_dg
import Theorems.hex_cf.hex_8f.Thm_GlobalTheory_CompanionTheory_UnfoldingAlt_Ti_ti_alg
import Theorems.hex_0f.hex_99.Thm_GlobalTheory_CompanionTheory_UnfoldingAlt_TrBasic_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open Ad3.R (G2 Jd md Dt KA Set0 Coord LInv pt dia2 pri)
open GlobalTheory.CompanionTheory.UnfoldingAlt
open scoped NumberField.AdeleRing ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnfoldingAlt GlobalTheory.CompanionTheory.UnfoldingAlt.TrGauge
namespace GlobalTheory.CompanionTheory.UnfoldingAlt.TrGauge
theorem _root_.solution (W : G3 → ℂ) (hW : ∀ (a : (𝔸[ℚ])ˣ) g, W (dg a a a * g) = W g) (a b : (𝔸[ℚ])ˣ) (k : G3) :
    tr W (dg (a * b) b 1 * k) = W (dg (b * a) a 1 * ((w3 : G3) * ti (dia dl3) * ti k)) := by
  have hd : dg (a * b)⁻¹ (a * b)⁻¹ (a * b)⁻¹ * dg (b * a) a 1 = dg 1⁻¹ b⁻¹ (a * b)⁻¹ := by
    have e1 : (a * b)⁻¹ * (b * a) = 1⁻¹ := by rw [mul_comm b a, inv_mul_cancel, inv_one]
    have e2 : (a * b)⁻¹ * a = b⁻¹ := by
      rw [mul_inv, mul_comm a⁻¹, mul_assoc, inv_mul_cancel, mul_one]
    rw [dg_mul, e1, e2, mul_one]
  rw [GlobalTheory.CompanionTheory.UnfoldingAlt.TrBasic.main.1 W, ← hW (a * b)⁻¹ (dg (b * a) a 1 * _), (GlobalTheory.CompanionTheory.UnfoldingAlt.Ti.ti_alg.1 _ _ _ _).1, ti_dg,
    ← mul_assoc (dg (a * b)⁻¹ (a * b)⁻¹ (a * b)⁻¹), hd, ← mul_assoc ((w3 : G3) * ti (dia dl3)), c_mul_dg,
    inv_one, mul_assoc]
end GlobalTheory.CompanionTheory.UnfoldingAlt.TrGauge
