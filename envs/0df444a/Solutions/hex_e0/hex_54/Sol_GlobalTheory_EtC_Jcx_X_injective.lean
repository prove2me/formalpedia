-- Prove2me | solution 1 for GlobalTheory.EtC.Jcx_X_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:19:25.97322+00:00
-- url     : https://prove2.me/submissions/844d31a8-6876-4e24-8f80-505ef1083094

import Mathlib
import Definitions.hex_aa.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveBundleFormulaOfUnitOnEtalePoints
import Definitions.hex_01.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrivV
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_2f.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CotDComp
import Definitions.hex_d8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroChains
import Definitions.hex_4b.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SxProdIsoHomSnd
import Definitions.hex_a7.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSheafProjBundleCochainPresheafEtaleStatement
import Definitions.hex_81.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NaturalSectionsLinearExtension
import Definitions.hex_fe.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveProjBundleModelCochainComplexX
import Theorems.hex_8e.hex_4b.Thm_GlobalTheory_EtC_injective_cotSheaf
import Theorems.hex_a7.hex_cf.Thm_GlobalTheory_T_isSheaf_projBundleCochainPresheaf_etale


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.EtC
open CupSpec
variable {R : Type} [CommRing R]
namespace GlobalTheory.EtC
theorem _root_.solution : ∀ (R : Type) [CommRing R] (q N : ℕ) (I : Cx R), (∀ n, CategoryTheory.Injective (I.X n)) →
    ∀ n, CategoryTheory.Injective ((Jcx R q N I).X n) := by
  intro R _ q N I hI n
  have hS := GlobalTheory.T.isSheaf_projBundleCochainPresheaf_etale R q N I n
  exact Injective.of_iso (sheafificationIso (⟨cotPre R q N I n, hS⟩ : Shv R)) (injective_cotSheaf q N I hI n hS)
end GlobalTheory.EtC
