-- Prove2me | solution 2 for GlobalTheory.SplitLinear.add_mem_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T22:22:35.895659+00:00
-- url     : https://prove2.me/submissions/3e880a32-4a6b-41f8-aca3-aa2a1410a8fd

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
import Definitions.hex_fb.hex_de.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmEqSumLattice
import Theorems.hex_49.hex_a4.Thm_GlobalTheory_SplitLinear_mem_iff_parts
import Theorems.hex_82.hex_d2.Thm_GlobalTheory_SplitLinear_isHalf_mono
import Theorems.hex_89.hex_9e.Thm_GlobalTheory_PlaceModel_isHalf_iff
import Theorems.hex_ef.hex_f5.Thm_GlobalTheory_PlaceModel_mem_half
import Theorems.hex_a6.hex_d2.Thm_GlobalTheory_SplitScalar_isHalf_iff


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
open GlobalTheory.PlaceModel GlobalTheory.PlaceDatum GlobalTheory.SplitHecke GlobalTheory.ThetaMove MeasureTheory
variable {D : D7} {S T : HSp D} {ψ : AddChar (AF D.host.F) ℂ}
variable {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
namespace GlobalTheory.SplitLinear
theorem _root_.solution {Λ : AddSubgroup (WO S T)} {a e : AE D} (hae : a * e = e) (h1 : ∀ u ∈ Λ, e • u ∈ Λ) (t : WO S T)
    {u : WO S T} (hu : IsHalf e u) :
    (t + u ∈ Λ ∧ IsHalf a (t + u)) ↔ (IsHalf a t ∧ (1 - e) • t ∈ Λ) ∧ e • t + u ∈ Λ := by
  have hu' := (mem_half S T).1 ((isHalf_iff S T).1 hu)
  have h0 : (1 - e) • u = 0 := by rw [sub_smul, one_smul, hu', sub_self]
  rw [mem_iff_parts h1, smul_add, smul_add, hu', h0, add_zero, isHalf_iff, isHalf_iff,
    AddSubgroup.add_mem_cancel_right _ ((isHalf_iff S T).1 (isHalf_mono hae hu))]
  exact ⟨fun h => ⟨⟨h.2, h.1.1⟩, h.1.2⟩, fun h => ⟨⟨h.1.2, h.2⟩, h.1.1⟩⟩
end GlobalTheory.SplitLinear
