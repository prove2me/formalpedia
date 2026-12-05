-- Prove2me | solution 1 for GlobalTheory.T.local_l_factor_product_bounded
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:02:02.086694+00:00
-- url     : https://prove2.me/submissions/e73457f3-f4a4-4e35-a060-472c42beb2cb

import Mathlib
import Definitions.hex_1a.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalLFactorProductBounded
import Mathlib
import Definitions.hex_40.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormEulerPolySubOneLe
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_da.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalLFactorProductBoundedStatement
import Theorems.hex_bd.hex_76.Thm_GlobalTheory_ZetaPartial_prod_norm_Lv_le
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
set_option maxHeartbeats 1000000
theorem solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (s : ℕ), 2 ≤ s → ∃ C : ℝ, ∀ S : Finset (HeightOneSpectrum (𝓞 F)), ∏ v ∈ S, ‖Lv (fun _ : HeightOneSpectrum (𝓞 E) => ({1} : Multiset ℂˣ)) v (s : ℂ)‖ ≤ C := by
  first | exact @GlobalTheory.ZetaPartial.prod_norm_Lv_le | exact GlobalTheory.ZetaPartial.prod_norm_Lv_le | (intros; apply GlobalTheory.ZetaPartial.prod_norm_Lv_le <;> assumption)
