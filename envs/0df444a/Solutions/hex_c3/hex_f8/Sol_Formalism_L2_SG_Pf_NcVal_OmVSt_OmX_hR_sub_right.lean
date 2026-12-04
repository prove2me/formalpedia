-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcVal.OmVSt.OmX.hR_sub_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:34:00.530725+00:00
-- url     : https://prove2.me/submissions/cd3b3f75-a717-4e17-a890-6a1d2f7feedd

import Mathlib
import Definitions.hex_70.hex_ca.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_OneMemOev
import Definitions.hex_4a.hex_c9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_OmVSDBwdHolds
import Theorems.hex_41.hex_b7.Thm_Formalism_L2_SG_Pf_NcVal_OmVSt_OmW_hR_add_right


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcVal Formalism.L2.SG.Pf.NcVal.OmVSt Formalism.L2.SG.Pf.NcVal.OmVSt.OmX
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocVol Formalism.L2.SG.TypedSets Formalism.L2.SG.Sub Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
  NumberField IsDedekindDomain Formalism.L2.SG.Pf.NcVal.OmVSt.OmW
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) (v : HeightOneSpectrum (𝓞 F))
namespace Formalism.L2.SG.Pf.NcVal.OmVSt.OmX
theorem _root_.solution {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (x y y' : Fin n → Fv F v ⊗[F] E) :
    hR (Fv F v) σ J x (y - y') = hR (Fv F v) σ J x y - hR (Fv F v) σ J x y' := by
  rw [eq_sub_iff_add_eq, ← hR_add_right, sub_add_cancel]
end Formalism.L2.SG.Pf.NcVal.OmVSt.OmX
