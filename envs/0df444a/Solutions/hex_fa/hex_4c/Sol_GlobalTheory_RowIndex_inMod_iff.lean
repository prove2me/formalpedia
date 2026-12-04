-- Prove2me | solution 1 for GlobalTheory.RowIndex.inMod_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:30:45.989356+00:00
-- url     : https://prove2.me/submissions/0d977af1-959b-4a11-8ebd-c41da45b74a7

import Mathlib
import Definitions.hex_51.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_HidaSetting
import Definitions.hex_8f.hex_6e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GapAtLeast
import Definitions.hex_2d.hex_e1.Def_Formalism_FrobeniusOrbits_RealSubfieldLeCompositum
import Definitions.hex_c6.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_VolRatioRows
import Definitions.hex_69.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_VolumeRatioEqSignatureIndex
import Theorems.hex_ec.hex_69.Thm_GlobalTheory_RowIndex_mem_mL

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open GlobalTheory.RowLev GlobalTheory.RowLev.Inhab IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.RowIndex
variable {I : AutInst}
namespace GlobalTheory.RowIndex
theorem _root_.solution (m : ℕ) (S : Set I.Lf) (y : VA I) : InMod I m (Subtype.val '' S) y ↔
    ∃ t ∈ Submodule.span (IntAf I.F I.E) S, ∃ z ∈ I.Lf, y = t.1 + (m : I.E ⊗[I.F] Af I.F) • z := by
  unfold InMod
  rw [← Submodule.coe_subtype, ← Submodule.map_span, Submodule.mem_sup]
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, u, hu, rfl⟩
    obtain ⟨z, hz, rfl⟩ := mem_mL.1 hu
    exact ⟨t, ht, z, hz, rfl⟩
  · rintro ⟨t, ht, z, hz, rfl⟩
    exact ⟨_, ⟨t, ht, rfl⟩, _, mem_mL.2 ⟨z, hz, rfl⟩, rfl⟩
end GlobalTheory.RowIndex
