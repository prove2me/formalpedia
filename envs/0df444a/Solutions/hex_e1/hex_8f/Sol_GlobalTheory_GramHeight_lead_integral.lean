-- Prove2me | solution 1 for GlobalTheory.GramHeight.lead_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:30:50.441547+00:00
-- url     : https://prove2.me/submissions/dd716ea4-a011-46ad-961c-2ed0f44c7dcb

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_fa.hex_2e.Def_Formalism_FlagUnipotentLattices_CardSubgroupsOfIndexLe
import Definitions.hex_58.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniquePlace
import Definitions.hex_29.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsZEquivGramBoundedMinorsStatement
import Definitions.hex_54.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EquivIntegral
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GramHeight
variable (D : D7)
namespace GlobalTheory.GramHeight
theorem _root_.solution {N : ℕ} (Z : Matrix (Fin N) (Fin N) D.host.E) (h : ∀ a b, IsIntegral ℤ (Z a b)) (l : ℕ) :
    IsIntegral ℤ (leadMinorE Z l) := by
  unfold leadMinorE
  split_ifs with hl
  · let S := integralClosure ℤ D.host.E
    let M : Matrix (Fin l) (Fin l) S := fun i j => ⟨Z (Fin.castLE hl i) (Fin.castLE hl j), h _ _⟩
    have hM : (algebraMap S D.host.E).mapMatrix M = Z.submatrix (Fin.castLE hl) (Fin.castLE hl) := by
      ext i j; rfl
    rw [← hM, ← RingHom.map_det]
    exact (M.det).2
  · exact isIntegral_zero
end GlobalTheory.GramHeight
