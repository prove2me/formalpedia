-- Prove2me | solution 1 for GlobalTheory.DiscChar.isUnitary_of_expId
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T17:07:20.940353+00:00
-- url     : https://prove2.me/submissions/4af899d9-f44b-4ff6-ae07-a75c3acd3e8c

import Mathlib
import Definitions.hex_57.hex_1e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsNormalisedOfIsDiscrete_4716b443fa233e01
import Definitions.hex_aa.hex_fb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsDiscreteOfIsNormalised_4239c47e35479b35
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_12.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFiniteMeasureQuotMeasure
import Definitions.hex_01.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyEquivContraOfChar
import Definitions.hex_c5.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharacterPrescribedCentre
import Definitions.hex_12.hex_b9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DiscreteSpectrumGLTwoOfCuspidalSpectrum_fe97da3f31f7b8b0
import Theorems.hex_dd.hex_8e.Thm_GlobalTheory_DiscSpec_Model_isUnitary_of_isNormalised


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.AutomorphicL2Unitary
open GlobalTheory GlobalTheory.DiscChar
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ} {ω χ : HChar E}
  {V : Submodule ℂ (Sm E a)}
namespace GlobalTheory.DiscChar
theorem _root_.solution (h : ∀ t, ω.1 (expId E t) = 1) : ω.IsUnitary := by
  refine (CG.isUnitary_ofChar_iff ω).1 ((CG.isUnitary_mk _).2 (Model.isUnitary_of_isNormalised ?_))
  rintro _ ⟨φ, hφ, rfl⟩ t g
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hφ
  change _ * (chiDet 1 ω _ : ℂ) = _ * (chiDet 1 ω _ : ℂ)
  rw [map_mul, splitCentre_eq_scalar, chiDet_scalar, pow_one, h, one_mul]
  rfl
end GlobalTheory.DiscChar
