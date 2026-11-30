-- Prove2me | solution 1 for GlobalTheory.EtC.CotSheaf.snd_mkS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:55:18.697115+00:00
-- url     : https://prove2.me/submissions/77433f0e-62d8-41bf-9545-5e43ac35e209

import Mathlib
import Definitions.hex_aa.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveBundleFormulaOfUnitOnEtalePoints
import Definitions.hex_01.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrivV
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_2f.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CotDComp
import Definitions.hex_d8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroChains
import Definitions.hex_f3.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjBundleCochainPresheafIsSheaf
import Theorems.hex_b2.hex_e8.Thm_GlobalTheory_EtC_CotSheaf_prodEquiv_apply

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
theorem _root_.solution {A B : Spc} {V : Scheme.{0}} (a : Sx A p V) (b : Sx B p V) : Sx.map prod.snd (mkS a b) = b := by
  have := (prodEquiv A B p V).apply_symm_apply (a, b)
  rw [prodEquiv_apply] at this
  exact congrArg Prod.snd this
end GlobalTheory.EtC.CotSheaf
