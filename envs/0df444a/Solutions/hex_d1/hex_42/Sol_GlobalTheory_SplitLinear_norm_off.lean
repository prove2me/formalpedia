-- Prove2me | solution 1 for GlobalTheory.SplitLinear.norm_off
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:22:03.226305+00:00
-- url     : https://prove2.me/submissions/be493137-9273-4fb3-ba8e-e74b2c14280a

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
import Theorems.hex_41.hex_03.Thm_GlobalTheory_IdemModTwo_tmul_one_inj
import Theorems.hex_9a.hex_9a.Thm_GlobalTheory_SplitDetCharacter_algebraMap_norm
import Theorems.hex_5b.hex_8c.Thm_GlobalTheory_SplitLinear_chart_e
import Theorems.hex_bc.hex_ae.Thm_GlobalTheory_SplitLinear_conj_off
import Theorems.hex_ee.hex_64.Thm_GlobalTheory_SplitLinear_off_norm
import Theorems.hex_5d.hex_c2.Thm_P2M_GlobalTheory_SplitLinear_off_norm___b11f40824bce
import Theorems.hex_77.hex_da.Thm_P2M_GlobalTheory_SplitLinear_off_norm__d86d987c8bdb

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
variable {D : D7} {e : AE D} {v : HeightOneSpectrum (𝓞 D.host.F)} {π : AE D →+* Fv D.host.F v}
theorem solution (he : IsSplitIdem D e) (hπ : GlobalTheory.SplitHecke.Chart e v π) {x : AE D} (hx : (1 - e) * x = 1 - e)
    {w : HeightOneSpectrum (𝓞 D.host.F)} (hw : w ≠ v) :
    evalV D.host.F w (sndA D.host.F (Algebra.norm (AF D.host.F) x)) = 1 := by
  obtain ⟨hee, hec, v', ε, ⟨α, rfl, -, hα0⟩, hsum⟩ := he

  have hv : v' = v := by
    by_contra hne
    have h1 := hπ.2.2.1 (pairA D.host.F 0 α)
    rw [← hsum, map_add, chart_e hee hπ, (hπ.2.1 _).2 hec, add_zero] at h1
    have h2 : evalV D.host.F v (sndA D.host.F (pairA D.host.F 0 α)) = 0 := hα0 v (Ne.symm hne)
    rw [h2] at h1
    exact one_ne_zero h1
  have hinj : Function.Injective (algebraMap (AF D.host.F) (AE D)) :=
    fun a b hab => GlobalTheory.IdemModTwo.tmul_one_inj hab
  have key : (1 - pairA D.host.F 0 α) * Algebra.norm (AF D.host.F) x = 1 - pairA D.host.F 0 α :=
    off_norm' (algebraMap (AF D.host.F) (AE D)) hinj hsum (GlobalTheory.SplitDetCharacter.algebraMap_norm x)
      (off_norm hx (conj_off hx) hec)
  have hw' : w ≠ v' := by rw [hv]; exact hw
  exact off_norm'' ((evalV D.host.F w).toRingHom.comp (sndA D.host.F).toRingHom) (hα0 w hw') key
