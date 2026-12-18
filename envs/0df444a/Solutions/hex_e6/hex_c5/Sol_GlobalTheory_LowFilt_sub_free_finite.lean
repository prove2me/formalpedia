-- Prove2me | solution 1 for GlobalTheory.LowFilt.sub_free_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T01:57:55.734692+00:00
-- url     : https://prove2.me/submissions/813ee7e3-9298-48c7-909d-42fb6faa068d

import Mathlib
import Definitions.hex_46.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EquivOfIsometryApply
import Definitions.hex_0b.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankIntEqFinrankRingOfIntegersMul
import Definitions.hex_aa.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveModOfSurjectiveModOpposite
import Theorems.hex_ad.hex_eb.Thm_GlobalTheory_LowFilt_datum_finite_int
import Theorems.hex_72.hex_da.Thm_GlobalTheory_LowFilt_datum_isTorsionFree_int
import Theorems.hex_c7.hex_ee.Thm_Formalism_L2_DIV_CoF_val_injective
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_7f.hex_5b.Thm_GlobalTheory_FrameCmp_Ind_of_injective
import Theorems.hex_0e.hex_f5.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PeriodMapPresentation_IsPeriodMap_map_smul
import Theorems.hex_2a.hex_96.Thm_GlobalTheory_Twist_SecModule_of_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LowDat GlobalTheory.LowFilt
noncomputable section
open GlobalTheory GlobalTheory.LowFilt
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.LowFilt
theorem _root_.solution (D : Datum H) (Z : Submodule (𝓞 E) D.La) : Module.Free ℤ Z ∧ Module.Finite ℤ Z := by
  haveI := datum_finite_int D
  haveI := datum_isTorsionFree_int D
  haveI : IsNoetherian ℤ D.La := isNoetherian_of_isNoetherianRing_of_finite ℤ D.La
  let f : Z →ₗ[ℤ] D.La := Z.subtype.toAddMonoidHom.toIntLinearMap
  have hf : Function.Injective f := Subtype.val_injective
  haveI : Module.Finite ℤ Z := Module.Finite.of_injective f hf
  haveI : Module.IsTorsionFree ℤ Z := hf.moduleIsTorsionFree f (fun r m => f.map_smul r m)
  exact ⟨inferInstance, inferInstance⟩
end GlobalTheory.LowFilt
