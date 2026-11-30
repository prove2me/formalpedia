-- Prove2me | solution 1 for GlobalTheory.EtC.CotSheaf.yres_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:05:02.070826+00:00
-- url     : https://prove2.me/submissions/6d69e0f9-53ec-4225-8b4a-c1b17e6ded91

import Mathlib
import Definitions.hex_aa.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveBundleFormulaOfUnitOnEtalePoints
import Definitions.hex_01.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrivV
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_2f.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CotDComp
import Definitions.hex_d8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroChains
import Definitions.hex_f3.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjBundleCochainPresheafIsSheaf
import Theorems.hex_c4.hex_50.Thm_GlobalTheory_EtC_CotSheaf_prod_ext
import Theorems.hex_d9.hex_92.Thm_GlobalTheory_EtC_CotSheaf_simplexImage_fst_schemeProductSimplexIdFirst
import Theorems.hex_0a.hex_c1.Thm_GlobalTheory_EtC_CotSheaf_simplexImage_snd_schemeProductSimplexIdFirst
import Theorems.hex_40.hex_06.Thm_GlobalTheory_EtC_CotSheaf_fst_pm
import Theorems.hex_f5.hex_a6.Thm_GlobalTheory_EtC_CotSheaf_snd_pm
import Theorems.hex_6c.hex_d8.Thm_GlobalTheory_EtC_CotSheaf_fst_res
import Theorems.hex_8d.hex_ee.Thm_GlobalTheory_EtC_CotSheaf_snd_res

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC GlobalTheory.EtC.CupSpec
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.CotSheaf
variable {p : ℕ}
namespace GlobalTheory.EtC.CotSheaf
theorem _root_.solution {F : Spc} {U V W : Scheme.{0}} (k : W ⟶ V) (y : Sx (sch.obj U ⨯ F) p V) :
    y.res k = Sx.map (prod.map (sch.map (k ≫ (Sx.map prod.fst y : V ⟶ U))) (𝟙 F)) (mk1 ((Sx.map prod.snd y).res k)) :=
  prod_ext (by rw [fst_pm, simplexImage_fst_schemeProductSimplexIdFirst, Category.id_comp, fst_res]) (by rw [snd_pm, simplexImage_snd_schemeProductSimplexIdFirst, snd_res])
end GlobalTheory.EtC.CotSheaf
