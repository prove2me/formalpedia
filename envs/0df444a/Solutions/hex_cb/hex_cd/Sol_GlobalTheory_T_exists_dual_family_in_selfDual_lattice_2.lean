-- Prove2me | solution 2 for GlobalTheory.T.exists_dual_family_in_selfDual_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T22:22:08.002305+00:00
-- url     : https://prove2.me/submissions/1e5d3d75-a056-45b1-b6f9-791ec601d41b

import Mathlib
import Definitions.hex_4a.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsDualFamilyInSelfDualLattice
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_bb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsPrincipalIdealRingOfHenselian
import Definitions.hex_e6.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsDualFamilyInSelfDualLatticeStatement
import Theorems.hex_32.hex_67.Thm_GlobalTheory_SelfDualFrame_exists_dual_family


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG GlobalTheory.LocOver
open scoped Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E] (M : Model F E), M.OK → ∀ {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V) (r : ℕ) (Fr : FrameD H r) (Λ : Submodule M.L.O V), H.IsSelfDual Λ → H.IsFrame Λ r Fr.f Fr.T → ∃ y : Fin (r + 1) → V, (∀ b, y b ∈ Λ) ∧ ∀ a b, H.h (y b) (Fr.f a) = if a = b then 1 else 0 := by
  first | exact @GlobalTheory.SelfDualFrame.exists_dual_family | exact GlobalTheory.SelfDualFrame.exists_dual_family | (intros; apply GlobalTheory.SelfDualFrame.exists_dual_family <;> assumption)
end _root_.GlobalTheory.T
