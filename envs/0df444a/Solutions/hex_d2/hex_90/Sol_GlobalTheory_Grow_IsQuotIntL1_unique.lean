-- Prove2me | solution 1 for GlobalTheory.Grow.IsQuotIntL1.unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:05:23.047416+00:00
-- url     : https://prove2.me/submissions/b4028c39-67af-4969-a709-076132544fb1

import Mathlib
import Definitions.hex_bb.hex_5f.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedSmooth
import Definitions.hex_b5.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OfInfProjInfMulOfFinProjFin
import Definitions.hex_ce.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_QuotIntegrableIffCutoff
import Definitions.hex_49.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHeightLeTwoMulQuotHeight
import Theorems.hex_e7.hex_a0.Thm_GlobalTheory_Grow_IsQuotIntL1_cutoff
import Theorems.hex_a1.hex_f7.Thm_GlobalTheory_Tw_exists_isCosetCutoff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Grow
open scoped TensorProduct NNReal ENNReal Topology
open NumberField IsDedekindDomain MeasureTheory Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
variable {G : Type} [Group G] [MeasurableSpace G] {R : Subgroup G}
variable {μR : Measure R} {μG : Measure G} {f f' : G → ℂ} {z z' : ℂ}
variable [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [BorelSpace G]
variable [LocallyCompactSpace G] [T2Space G] [SFinite μG] [μG.IsMulLeftInvariant] [μR.IsHaarMeasure] [μR.IsInvInvariant]
namespace GlobalTheory.Grow
namespace IsQuotIntL1
theorem _root_.solution (hR : IsClosed (R : Set G)) (h : IsQuotIntL1 μR μG f z) (h' : IsQuotIntL1 μR μG f z') :
    z = z' := by
  obtain ⟨β, -, hβ⟩ := GlobalTheory.Tw.exists_isCosetCutoff (μT := μR) hR
  have : LocallyCompactSpace R := hR.locallyCompactSpace
  have : SecondCountableTopology R := TopologicalSpace.Subtype.secondCountableTopology (R : Set G)
  rw [(h.cutoff hβ).2, (h'.cutoff hβ).2]
end IsQuotIntL1
end GlobalTheory.Grow
