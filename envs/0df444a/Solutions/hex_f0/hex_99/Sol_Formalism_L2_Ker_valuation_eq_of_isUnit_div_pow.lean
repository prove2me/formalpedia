-- Prove2me | solution 1 for Formalism.L2.Ker.valuation_eq_of_isUnit_div_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T04:46:32.399496+00:00
-- url     : https://prove2.me/submissions/12fec996-c569-4ffd-a380-0d91d6ad0dc6

import Mathlib
import Definitions.hex_2b.hex_6c.Def_Formalism_LocalToGlobal_KernelLattices_MuProd
import Definitions.hex_66.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PenultimateKernelDiamondInvariant
import Definitions.hex_ef.hex_01.Def_Formalism_LocalToGlobal_Columns_ReductionExistsInLatticeStabilizerHolds
import Definitions.hex_ab.hex_cb.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_MlZFacSupport
import Theorems.hex_20.hex_1e.Thm_Formalism_L2_Ker_ml_ne_zero
import Theorems.hex_37.hex_16.Thm_Formalism_L2_Ker_ml_unit_inv
import Theorems.hex_c5.hex_46.Thm_Formalism_L2_Ker_ml_unit_mul
import Theorems.hex_a9.hex_af.Thm_Formalism_L2_Ker_ml_qpow_unit
import Theorems.hex_f2.hex_7d.Thm_Formalism_L2_Ker_isUnit_div_pow_valuation
import Theorems.hex_d9.hex_6a.Thm_Formalism_L2_Col_ciQ_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)}
namespace Formalism.L2.Ker
theorem _root_.solution (q : ℕ) (hq : ((q : ℕ) : 𝓞 E) ∈ P.asIdeal) (hu : ((q : ℕ) : 𝓞 E) ∉ P.asIdeal ^ 2) (a : E) (z : ℤ)
    (h : IsUnit (redP P (a / (q : E) ^ z))) : LocE.vP P q a = z := by
  have hq0 : (q : E) ≠ 0 := ciQ_ne_zero hu
  have ha : a ≠ 0 := by
    rintro rfl
    rw [zero_div] at h
    exact ml_ne_zero h rfl
  have h1 := isUnit_div_pow_valuation q hq hu a ha
  have h2 := ml_unit_mul h (ml_unit_inv h1)
  have e : a / (q : E) ^ z * (a / (q : E) ^ LocE.vP P q a)⁻¹ = (q : E) ^ (LocE.vP P q a - z) := by
    rw [zpow_sub₀ hq0]
    have hz : (q : E) ^ z ≠ 0 := zpow_ne_zero _ hq0
    have hn : (q : E) ^ LocE.vP P q a ≠ 0 := zpow_ne_zero _ hq0
    field_simp
  rw [e] at h2
  have := ml_qpow_unit hq _ h2
  omega
end Formalism.L2.Ker
