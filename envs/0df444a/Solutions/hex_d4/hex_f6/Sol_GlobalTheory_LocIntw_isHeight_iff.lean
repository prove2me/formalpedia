-- Prove2me | solution 1 for GlobalTheory.LocIntw.isHeight_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T06:39:39.342749+00:00
-- url     : https://prove2.me/submissions/c4c1db49-7dc7-45e9-937b-7ae5a92c1225

import Mathlib
import Definitions.hex_e3.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedHermN
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_c7.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaDecompositionUnitary
import Definitions.hex_35.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsBlockMatrixTwoByTwoFinEq
import Theorems.hex_c4.hex_43.Thm_GlobalTheory_LocIntw_hgtUp_mul
import Theorems.hex_0e.hex_c0.Thm_GlobalTheory_LocIntw_exists_mul_adele
import Theorems.hex_14.hex_26.Thm_GlobalTheory_LocIntw_isIwasawaUp_ad
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal TensorProduct
open MeasureTheory NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU GlobalTheory.Doubling
open GlobalTheory GlobalTheory.LocIntw
open Formalism.BasicNotions Formalism.L2.Theta Formalism.IndefR.Datum
variable (D : D7) (n : ℕ)
variable {D n}
namespace GlobalTheory.LocIntw
theorem _root_.solution {H : StdUnn.G D n → ℝ≥0} :
    StdUnn.IsHeight H ↔ H = hgtUp _ D.sp.cm.sig (StdUnn.Jst D n) (absA D) (StdUnn.K D n) := by
  constructor
  · intro h
    funext g
    obtain ⟨p, k, hk, rfl⟩ := exists_mul_adele D n g
    rw [hgtUp_mul (isIwasawaUp_ad D n) p hk]
    exact h p p.2 (leviUp _ _ _ p) rfl k hk
  · rintro rfl p hp a ha k hk
    rw [show a = leviUp (AF D.host.F) D.sp.cm.sig (StdUnn.Jst D n) ⟨p, hp⟩ from Units.ext ha.symm]
    exact hgtUp_mul (isIwasawaUp_ad D n) ⟨p, hp⟩ hk
end GlobalTheory.LocIntw
