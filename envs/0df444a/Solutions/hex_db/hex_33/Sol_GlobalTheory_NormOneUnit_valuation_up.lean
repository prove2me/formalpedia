-- Prove2me | solution 1 for GlobalTheory.NormOneUnit.valuation_up
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T21:09:11.499363+00:00
-- url     : https://prove2.me/submissions/b26111d0-3cea-4c16-a596-518f38368fc8

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_83.hex_53.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfCongSet
import Definitions.hex_26.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinAfMemIntUIff
import Definitions.hex_0b.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalIdeleSndSelf
import Definitions.hex_61.hex_19.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CharacterValueAtT
import Definitions.hex_46.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemDivsOfMem
import Definitions.hex_2b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemZmuOfPowPred
import Definitions.hex_0b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsOfStarEq
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_1f.hex_f3.Thm_GlobalTheory_CharVal_valuation_conjP
import Theorems.hex_b1.hex_e0.Thm_P2M_GlobalTheory_CharVal_Vp_conjP_conjP__1c1eac323651
import Theorems.hex_ac.hex_08.Thm_P2M_GlobalTheory_CharVal_conjP_conjP__30e8d6e9d4f6


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
open Formalism.L2.Host (HChar atFin upF aboveF IsUnitAt ordF)
open GlobalTheory.CharVal (valuation_conjP conjP_conjP')
open GlobalTheory GlobalTheory.NormOneUnit
variable {E : Type} [Field E] [NumberField E]
variable [StarRing E] {F : Type} [Field F] [NumberField F] [Algebra F E]
omit [StarRing E]
namespace GlobalTheory.NormOneUnit
theorem _root_.solution (hr : Module.finrank F E = 2)
    (hu : ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal.ramificationIdxIn (𝓞 E) = 1) (Q : HeightOneSpectrum (𝓞 E)) (x : F) :
    Q.valuation E (algebraMap F E x) = (Q.under (𝓞 F)).valuation F x := by
  classical
  have : Algebra.IsQuadraticExtension F E := { finrank_eq_two' := hr }
  let _ : MulSemiringAction Gal(E/F) (𝓞 E) := IsIntegralClosure.MulSemiringAction (𝓞 F) F E (𝓞 E)
  have := IsGaloisGroup.of_isFractionRing Gal(E/F) (𝓞 F) (𝓞 E) F E
  have hv0 : (Q.under (𝓞 F)).asIdeal ≠ ⊥ := (Q.under (𝓞 F)).ne_bot
  have : Q.asIdeal.LiesOver (Q.under (𝓞 F)).asIdeal := ⟨rfl⟩
  have he : Q.asIdeal.ramificationIdx (𝓞 F) = 1 := by
    rw [← Ideal.ramificationIdxIn_eq_ramificationIdx (Q.under (𝓞 F)).asIdeal Q.asIdeal Gal(E/F)]
    exact hu _
  have he' : (Q.under (𝓞 F)).asIdeal.ramificationIdx' Q.asIdeal = 1 := by
    rw [Ideal.ramificationIdx'_eq_ramificationIdx (p := (Q.under (𝓞 F)).asIdeal) (q := Q.asIdeal) hv0]
    exact he
  have hwv := IsDedekindDomain.HeightOneSpectrum.valuation_liesOver (K := F) E (Q.under (𝓞 F)) Q x
  rw [he', pow_one] at hwv
  exact hwv.symm
end GlobalTheory.NormOneUnit
