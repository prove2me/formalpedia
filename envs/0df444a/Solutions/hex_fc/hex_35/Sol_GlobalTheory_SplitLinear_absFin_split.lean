-- Prove2me | solution 1 for GlobalTheory.SplitLinear.absFin_split
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:24:30.110142+00:00
-- url     : https://prove2.me/submissions/16486550-053e-4f6c-aacb-3c3601dd7bc5

import Mathlib
import Definitions.hex_70.hex_09.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SplitLinearModelNorm
import Definitions.hex_48.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentMulCutSubOneEntry
import Definitions.hex_be.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilRepThetaDatumHalfEqSmul
import Definitions.hex_5e.hex_44.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPlaceChartOfSplitIdempotent
import Definitions.hex_62.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSplitSupportedUnitaryComponent
import Definitions.hex_5d.hex_63.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsNsmulActO
import Definitions.hex_02.hex_17.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitChartUniformiserAndResidueCard
import Definitions.hex_19.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RelativeLatticeVolumeOfDetValuation
import Definitions.hex_fb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryGroupCharacterOfHeckeChar
import Definitions.hex_e4.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RelIndexMatrixLattice
import Theorems.hex_17.hex_a6.Thm_GlobalTheory_SplitLinear_norm_at
import Theorems.hex_d1.hex_42.Thm_GlobalTheory_SplitLinear_norm_off
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SplitLinear
open GlobalTheory.IndefiniteRowSideFullHecke.SplitLinearModelNorm
theorem solution : ∀ (D : D7) (e : AE D) (v : HeightOneSpectrum (𝓞 D.host.F)) (π : AE D →+* Fv D.host.F v), IsSplitIdem D e → GlobalTheory.SplitHecke.Chart e v π → ∀ x : (AE D)ˣ, (1 - e) * (x : AE D) = 1 - e → GlobalTheory.IndefiniteRowSideFullHecke.SplitLinearModelNorm.absFin D x = GlobalTheory.IndefiniteRowSideFullHecke.SplitLinearModelNorm.absV D.host.F v (Units.map π.toMonoidHom x) := by
  intro D e v π he hπ x hx
  have hec : e * cA D e = 0 := he.2.1
  unfold absFin
  rw [finprod_eq_single _ v]
  · congr 1
    exact Units.ext (norm_at hec hπ hx)
  · intro w hw
    have h1 : normV D w x = 1 := Units.ext (norm_off he hπ hx hw)
    rw [h1]
    simp [absV]
