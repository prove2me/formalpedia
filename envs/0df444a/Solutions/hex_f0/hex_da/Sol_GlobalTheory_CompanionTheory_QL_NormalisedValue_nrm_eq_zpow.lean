-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.QL.NormalisedValue.nrm_eq_zpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-24T13:32:19.707627+00:00
-- url     : https://prove2.me/submissions/3aeb19d2-d5a5-4774-aff8-4acb36091431

import Definitions.hex_55.hex_e3.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_InstBorelGL
import Definitions.hex_ce.hex_74.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LocalFieldUniformizerNormProperties
import Theorems.hex_fe.hex_13.Thm_GlobalTheory_CompanionTheory_QL_NormalisedValue_val_mul_zpow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GlobalTheory.CompanionTheory.QL
open scoped ComplexConjugate ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.QL GlobalTheory.CompanionTheory.QL.NormalisedValue
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {O : Subring F} {ϖ : F} {nrm : AbsoluteValue F ℝ} {q : ℕ}
namespace GlobalTheory.CompanionTheory.QL.NormalisedValue
theorem _root_.solution (h : LF O ϖ nrm q) {x : F} {e : ℤ}
    (he : ValuativeRel.valuation F x = ValuativeRel.valuation F ϖ ^ e) :
    nrm x = (q : ℝ) ^ (-e) := by
  have h1 : nrm (x * ϖ ^ (-e)) = 1 := h.nrm_unit _ (val_mul_zpow h he)
  have hdecomp : x = x * ϖ ^ (-e) * ϖ ^ e := by
    rw [mul_assoc, ← zpow_add₀ h.ne, neg_add_cancel, _root_.zpow_zero, mul_one]
  have hz : nrm (ϖ ^ e) = nrm ϖ ^ e := by
    first
      | exact map_zpow₀ nrm ϖ e
      | exact map_zpow₀ nrm.toMonoidWithZeroHom ϖ e
  conv_lhs => rw [hdecomp]
  rw [map_mul, h1, one_mul, hz, h.nrm_pi, _root_.inv_zpow']
end GlobalTheory.CompanionTheory.QL.NormalisedValue
