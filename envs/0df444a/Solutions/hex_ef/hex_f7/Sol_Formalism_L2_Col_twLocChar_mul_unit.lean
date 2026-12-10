-- Prove2me | solution 1 for Formalism.L2.Col.twLocChar_mul_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T08:13:13.425848+00:00
-- url     : https://prove2.me/submissions/efb19334-9df1-4dac-8ff5-7299cbd5e2cd

import Definitions.hex_53.hex_ff.Def_Formalism_LocalToGlobal_Columns_ChainTwAux
import Definitions.hex_17.hex_67.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerHypAll
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_91.hex_86.Def_Formalism_LocalToGlobal_Columns_ExistsNeZeroOfFirstUnfoldingNeZero
import Theorems.hex_d0.hex_d7.Thm_P2M_Formalism_L2_Col_isUnit_reduction_mul_iff__cb1b26f0f23b
import Theorems.hex_52.hex_e8.Thm_Formalism_L2_Col_valuationAt_mul_unit
import Theorems.hex_17.hex_1c.Thm_Formalism_L2_Col_BasePi_ne_zero
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)}
namespace Formalism.L2.Col
theorem _root_.solution (q : ℕ) (cq : K) (χ : (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ) {a u : E} (hu0 : u ≠ 0) (hu : IntAt P u) (hu' : IntAt P u⁻¹)
    (ha : LocE.locChar (P := P) q cq χ a ≠ 0) : LocE.locChar (P := P) q cq χ (a * u) ≠ 0 := by
  unfold LocE.locChar at ha ⊢
  rw [valuationAt_mul_unit q hu0 hu hu']
  have h1 := left_ne_zero_of_mul ha
  have h2 := right_ne_zero_of_mul ha
  refine mul_ne_zero h1 ?_
  have hU : IsUnit (redP P (a / (q : E) ^ LocE.vP P q a)) := by
    by_contra hn
    unfold LocE.unitV at h2
    rw [dif_neg hn] at h2
    exact h2 rfl
  have hU' : IsUnit (redP P (a * u / (q : E) ^ LocE.vP P q a)) := by
    have e : a * u / (q : E) ^ LocE.vP P q a = a / (q : E) ^ LocE.vP P q a * u := by ring
    rw [e, isUnit_reduction_mul_iff₂ hu0 hu hu']
    exact hU
  unfold LocE.unitV
  rw [dif_pos hU']
  exact Units.ne_zero _
end Formalism.L2.Col
