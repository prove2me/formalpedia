-- Prove2me | solution 1 for GlobalTheory.RowIndex.mem_mL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:19:41.468953+00:00
-- url     : https://prove2.me/submissions/d3d86bdb-6f70-4c66-9dfe-f317b51a16a0

import Mathlib
import Definitions.hex_51.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_HidaSetting
import Definitions.hex_8f.hex_6e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GapAtLeast
import Definitions.hex_2d.hex_e1.Def_Formalism_FrobeniusOrbits_RealSubfieldLeCompositum
import Definitions.hex_c6.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_VolRatioRows
import Definitions.hex_69.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_VolumeRatioEqSignatureIndex
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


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
theorem _root_.solution {m : ℕ} {x : VA I} : x ∈ mL I m ↔ ∃ z ∈ I.Lf, x = (m : I.E ⊗[I.F] Af I.F) • z := by
  refine ⟨fun h => ?_, fun h => Submodule.subset_span h⟩
  induction h using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact ⟨0, zero_mem _, (smul_zero _).symm⟩
  | add x y _ _ hx hy =>
    obtain ⟨z, hz, rfl⟩ := hx
    obtain ⟨z', hz', rfl⟩ := hy
    exact ⟨z + z', add_mem hz hz', (smul_add _ _ _).symm⟩
  | smul a x _ hx =>
    obtain ⟨z, hz, rfl⟩ := hx
    exact ⟨a • z, Submodule.smul_mem _ a hz, smul_comm (a : I.E ⊗[I.F] Af I.F) _ z⟩
end GlobalTheory.RowIndex
