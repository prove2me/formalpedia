-- Prove2me | Theorems.hex_04.hex_88.Thm_GlobalTheory_SobClass_ClassMeas_slice_le
-- name    : GlobalTheory.SobClass.ClassMeas.slice_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:12:51.545351+00:00
-- url     : https://prove2.me/theorems/0488f337-09f0-5e30-85d9-79f9b5481fd2
-- title:
--   Class Meas: slice le
-- statement:
--   The Class Meas construction uses the slice le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeasurablePeriodicArchRestriction.lean#L17-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeasurablePeriodicArchRestriction.lean#L17-L69

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_af.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DHRealAdSmul
import Definitions.hex_6e.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousSlice
import Definitions.hex_92.hex_52.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactAdeleRingModNumberField
import Definitions.hex_26.hex_81.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsApprox
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurablePeriodicArchRestriction
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThetaDecay
open scoped TensorProduct NNReal Matrix
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.SobClass GlobalTheory.SobClass.ClassMeas

theorem GlobalTheory.SobClass.ClassMeas.slice_le {G V : Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsAddHaarMeasure]
    [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [LocallyCompactSpace V] [T2Space V]
    [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V] (ν₀ : Measure V) [ν₀.IsAddHaarMeasure]
    (ι : V →+ G) (π : G →+ V) (hι : Continuous ι) (hπ : Continuous π) (hπι : ∀ t, π (ι t) = t) {K : Set G}
    (hK : IsCompact K) (h0 : {w | w - ι (π w) ∈ K} ∈ 𝓝 (0 : G)) :
    ∃ c : NNReal, ∀ (J : Type) [Fintype J] (t : J → G) (K' : Set G), IsCompact K' → (∀ k ∈ K, ∃ j, k - t j ∈ K') →
      ∀ f : G → ENNReal, (∀ x, ∀ k ∈ K', f (x + k) = f x) → ∀ x, Measurable (fun y => f (x + ι y)) →
        ∫⁻ y, f (x + ι y) ∂ν₀ ≤ c * (Fintype.card J * ∫⁻ w, f w ∂μ) := by sorry
