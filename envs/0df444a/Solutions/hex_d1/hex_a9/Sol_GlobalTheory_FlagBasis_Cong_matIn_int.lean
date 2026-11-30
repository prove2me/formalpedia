-- Prove2me | solution 1 for GlobalTheory.FlagBasis.Cong.matIn_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T01:02:06.217402+00:00
-- url     : https://prove2.me/submissions/6d9d4da3-9360-434b-8d46-e2a2bbe4658c

import Mathlib
import Definitions.hex_3b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagLevelCharacterEqPsiDivN
import Definitions.hex_30.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LevelCongruenceIffFlagConditions

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.DIV GlobalTheory.FlagBasis
open scoped TensorProduct
open GlobalTheory GlobalTheory.FlagBasis GlobalTheory.FlagBasis.Cong
namespace GlobalTheory.FlagBasis.Cong
theorem _root_.solution (I : AutInst) (β : GL (Fin I.n) (I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F)) (x : I.Gf)
    (hx : (x : GL (Fin I.n) (I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F)) ∈ St β) (i j : Fin I.n) : (matIn I β x - 1) i j ∈ IntAf I.F I.E := by
  obtain ⟨y, hy⟩ := hx
  have : β⁻¹ * (x : GL (Fin I.n) (I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F)) * β = intGL I.F I.E I.n y := by
    rw [← hy]
    show β⁻¹ * (β * intGL I.F I.E I.n y * β⁻¹) * β = _
    group
  unfold matIn
  rw [this, Matrix.sub_apply, Matrix.one_apply]
  refine sub_mem (y.1 i j).2 ?_
  split_ifs
  · exact one_mem _
  · exact zero_mem _
end GlobalTheory.FlagBasis.Cong
