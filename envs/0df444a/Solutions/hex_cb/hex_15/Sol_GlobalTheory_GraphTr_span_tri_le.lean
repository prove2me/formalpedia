-- Prove2me | solution 1 for GlobalTheory.GraphTr.span_tri_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T06:54:48.939654+00:00
-- url     : https://prove2.me/submissions/aef1d7f0-33b6-45ec-aa95-f44e39e09a49

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_53.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_VolPin
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_0f.hex_24.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PlacesOf
import Definitions.hex_54.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalIsometryExtendsLocalIsometry
import Definitions.hex_49.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalThetaGraphRationalIsometryMovedLattice

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.HL GlobalTheory.LocOver
open scoped Pointwise ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.GraphTr
namespace GlobalTheory.GraphTr
theorem _root_.solution {K W : Type*} [Semiring K] [AddCommMonoid W] [Module K W] {n r : ℕ}
    (f g : Fin n → W) (A : Matrix (Fin n) (Fin n) K) (hA : ∀ a b, b < a → A a b = 0)
    (hg : ∀ b, g b = ∑ a, A a b • f a) :
    Submodule.span K (g '' {i | (i : ℕ) < r}) ≤ Submodule.span K (f '' {i | (i : ℕ) < r}) := by
  rw [Submodule.span_le]
  rintro _ ⟨b, hb, rfl⟩
  rw [hg b]
  refine Submodule.sum_mem _ fun a _ => ?_
  by_cases hab : b < a
  · rw [hA a b hab, zero_smul]; exact Submodule.zero_mem _
  · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, ?_, rfl⟩)
    show (a : ℕ) < r
    exact lt_of_le_of_lt (Fin.le_iff_val_le_val.1 (not_lt.1 hab)) hb
end GlobalTheory.GraphTr
