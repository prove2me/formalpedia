-- Prove2me | solution 1 for Formalism.L2.SG.Pf.StabilizerMassQuotient.card_stab_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:18:36.735264+00:00
-- url     : https://prove2.me/submissions/e445a6d2-5340-4a2a-b976-3f3a04076f7c

import Mathlib
import Definitions.hex_1d.hex_23.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabilizerMassQuotient

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.StabilizerMassQuotient
variable (Γ : Type*) [Group Γ]
variable {Γ}
namespace Formalism.L2.SG.Pf.StabilizerMassQuotient
theorem _root_.solution {A : Type*} [MulAction Γ A] (g : Γ) (a : A) :
    Nat.card (MulAction.stabilizer Γ (g • a)) = Nat.card (MulAction.stabilizer Γ a) := by
  refine Nat.card_congr
    { toFun := fun s => ⟨g⁻¹ * (s : Γ) * g, by
        rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, MulAction.mem_stabilizer_iff.1 s.2,
          inv_smul_smul]⟩
      invFun := fun t => ⟨g * (t : Γ) * g⁻¹, by
        rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, inv_smul_smul,
          MulAction.mem_stabilizer_iff.1 t.2]⟩
      left_inv := fun s => Subtype.ext (by first | simp [mul_assoc] | group)
      right_inv := fun t => Subtype.ext (by first | simp [mul_assoc] | group) }
end Formalism.L2.SG.Pf.StabilizerMassQuotient
