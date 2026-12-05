-- Prove2me | solution 1 for GlobalTheory.VolumeIndep.volumeInvariance
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:31:54.444455+00:00
-- url     : https://prove2.me/submissions/02105231-e7b9-46de-ae6f-fb01ee595eac

import Mathlib
import Definitions.hex_5a.hex_1d.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SignatureLatticeIndependence
import Definitions.hex_2a.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RightInvariantOfFiniteCovolume
import Definitions.hex_a7.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsVolumeTransportOfLatticeIsometry
import Definitions.hex_9c.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMulRightInvariantHaarAdelicUnitaryGroupHermiti
import Definitions.hex_87.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsFundamentalDomainMap
import Theorems.hex_1c.hex_fe.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_Unfold_countableGamma
import Theorems.hex_7b.hex_17.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_Unfold_measurableConstSMul_subgroup
import Theorems.hex_08.hex_43.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_Unfold_measurableMulHA
import Theorems.hex_b9.hex_eb.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_Unfold_smulInvariant_subgroup
import Theorems.hex_a1.hex_7e.Thm_GlobalTheory_VolumeRatioTypings_isVol_of_isometry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.VolumeIndep
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta
open GlobalTheory.VolTransport GlobalTheory.IndefiniteRowSideFullHecke.SignatureLatticeIndependence
open scoped TensorProduct Matrix ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
theorem solution (D : D7) : VolumeInvariance D := by
  intro hT V V' P Q hV hV' ⟨e, he⟩
  have pos : ∀ W : HSp D, HasSignatureEverywhere W P Q → 0 < D.vol W := fun W hW => by
    obtain ⟨⟨μ, hμ⟩, hall⟩ := hT W P Q hW.1 hW.2
    obtain ⟨⟨𝓕, h𝓕⟩, hv⟩ := hall μ hμ
    have := Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.Unfold.measurableMulHA D.sp.cm.sig W.gram
    have := hμ.1
    have : Countable (GQ W) := Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.Unfold.countableGamma _ _
    have := Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.Unfold.measurableConstSMul_subgroup (GQ W)
    have := Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.Unfold.smulInvariant_subgroup (GQ W) μ
    have h𝓕' : IsFundamentalDomain (GQ W) 𝓕 μ := h𝓕
    have := h𝓕'.measure_ne_zero (NeZero.ne μ)
    rw [hv 𝓕 h𝓕] at this
    exact ENNReal.ofReal_pos.1 (pos_iff_ne_zero.2 this)
  have h1 : GlobalTheory.IndefiniteRowSideFullHecke.VolumePerpendicular.IsVol D V P Q (D.vol V) := ⟨pos V hV, hT V P Q hV.1 hV.2⟩
  have h2 := GlobalTheory.VolumeRatioTypings.isVol_of_isometry V V' e he h1
  obtain ⟨⟨μ, hμ⟩, hall⟩ := hT V' P Q hV'.1 hV'.2
  obtain ⟨⟨𝓕, h𝓕⟩, hv⟩ := hall μ hμ
  exact (ENNReal.ofReal_eq_ofReal_iff (pos V hV).le (pos V' hV').le).1
    (((h2.2.2 μ hμ).2 𝓕 h𝓕).symm.trans (hv 𝓕 h𝓕))
