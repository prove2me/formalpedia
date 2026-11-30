-- Prove2me | solution 1 for GlobalTheory.LocLanglands.MeasTest.eps_unram
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:49:21.975133+00:00
-- url     : https://prove2.me/submissions/134676e9-997c-46bb-acb6-db358116826f

import Mathlib
import Definitions.hex_b4.hex_62.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DeligneLocalConstants_6164282d955fb84b
import Definitions.hex_f0.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GaussSumNeZeroOfRamified
import Definitions.hex_17.hex_39.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLocalLanglands
import Definitions.hex_02.hex_94.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PowFamIsDeligneMeas_ee55ad628f123fc7
import Theorems.hex_fc.hex_a0.Thm_GlobalTheory_LocLanglands_MeasTest_tate_unique
import Theorems.hex_6d.hex_47.Thm_GlobalTheory_LocLanglands_MeasTest_tate_unram
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_6f.hex_96.Thm_GlobalTheory_SmGL_isSmoothChar_of_isUnram


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.WeilDeligne
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.LocLanglands GlobalTheory.LocLanglands.MeasTest
variable {Ω : Type} [Field Ω] {A : ValuationSubring Ω}
namespace GlobalTheory.LocLanglands.MeasTest
theorem _root_.solution {ε : EpsMeasFamily A} (hε : IsDeligneMeas ε) {L : Type} [Field L] [NumberField L] [Algebra L Ω]
    [IsAlgClosure L Ω] {v : HeightOneSpectrum (𝓞 L)} {h : IsPlaceOver A v} {ψ : AddChar (v.adicCompletion L) Circle}
    (hψ : Continuous ψ) (h1 : ψ ≠ 1) {t : ℝ} (ht : 0 < t) {a : Weil h →* (v.adicCompletion L)ˣ} (ha : IsLocalArtin h a)
    {c : (v.adicCompletion L)ˣ} (hc : HasConductor ψ c) {χ : (v.adicCompletion L)ˣ →* ℂˣ} (hχ : IsUnram χ) :
    (ε L v h ψ t (WD.lpOfChar h (χ.comp a) (ha.smooth (isSmoothChar_of_isUnram hχ))) : ℂ) =
      ((t * nabs _ c : ℝ) : ℂ) * ((χ c)⁻¹ : ℂˣ) :=
  tate_unique (hε.char L v h ψ hψ h1 t ht a ha χ (isSmoothChar_of_isUnram hχ)) (tate_unram hc hχ)
end GlobalTheory.LocLanglands.MeasTest
