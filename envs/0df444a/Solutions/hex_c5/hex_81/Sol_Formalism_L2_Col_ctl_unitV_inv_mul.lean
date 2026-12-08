-- Prove2me | solution 1 for Formalism.L2.Col.ctl_unitV_inv_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T17:06:56.969855+00:00
-- url     : https://prove2.me/submissions/efdae223-5b80-4a0c-af14-1ca6dc3438fe

import Definitions.hex_77.hex_01.Def_Formalism_LocalToGlobal_Columns_ChainTopLaw
import Definitions.hex_b6.hex_9f.Def_Formalism_LocalToGlobal_Columns_ReferenceKernelEquivOfLastComponent
import Definitions.hex_b1.hex_66.Def_Formalism_LocalToGlobal_Columns_ChainTopLawB
import Theorems.hex_2a.hex_e2.Thm_Formalism_L2_Col_ciXiUnitG_unit
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution {K : Type} [Field K] (χ : (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ) {a b : E} (hab : redP P a = redP P b)
    (hU : IsUnit (redP P a)) : LocE.unitV χ⁻¹ a * LocE.unitV χ b = 1 := by
  have hU' : IsUnit (redP P b) := hab ▸ hU
  unfold LocE.unitV
  rw [dif_pos hU, dif_pos hU', MonoidHom.inv_apply, Units.val_inv_eq_inv_val]
  have : hU.unit = hU'.unit := Units.ext (by rw [IsUnit.unit_spec, IsUnit.unit_spec, hab])
  rw [this, inv_mul_cancel₀ (Units.ne_zero _)]
end Formalism.L2.Col
