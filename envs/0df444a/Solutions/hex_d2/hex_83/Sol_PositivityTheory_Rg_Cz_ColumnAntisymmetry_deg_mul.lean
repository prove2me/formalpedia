-- Prove2me | solution 1 for PositivityTheory.Rg.Cz.ColumnAntisymmetry.deg_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-25T11:42:19.126014+00:00
-- url     : https://prove2.me/submissions/285845f9-4814-4c02-a0e1-a8effe0702aa

import Definitions.hex_50.hex_f8.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_TensorRelationsGL_PColAntiB
import Definitions.hex_9b.hex_0d.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_TensorRelationsGL_PColAntiA
import Theorems.hex_0e.hex_92.Thm_PositivityTheory_Rg_Cz_ColumnAntisymmetry_deg_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.REAL Matrix
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Cz
open PositivityTheory.Rg.Cz.ColumnAntisymmetry
variable {n : ℕ} {M : Type} [AddCommGroup M] [Module ℂ M]
variable {m : ℕ} {E : Fin n → Fin n → Module.End ℂ M}
namespace PositivityTheory.Rg.Cz.ColumnAntisymmetry
theorem _root_.solution {d d' : ℕ} {g h : Module.End ℂ (TV n M (Fin m))} (hg : Deg E d g) (hh : Deg E d' h) :
    Deg E (d + d') (g * h) := by
  induction hh with
  | one d' => rw [mul_one]; exact deg_mono hg _ (by omega)
  | add _ _ ih1 ih2 => rw [mul_add]; exact Deg.add ih1 ih2
  | smul c _ ih => rw [mul_smul_comm]; exact Deg.smul c ih
  | om p _ ih => rw [← mul_assoc]; exact Deg.om p ih
  | perm σ _ ih => rw [← mul_assoc]; exact Deg.perm σ ih
end PositivityTheory.Rg.Cz.ColumnAntisymmetry
