-- Prove2me | solution 1 for Formalism.L2.Col.rowTyG_sharp_mem_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T23:56:57.238503+00:00
-- url     : https://prove2.me/submissions/831658c2-cab8-441e-82bd-03be97b70fef

import Definitions.hex_59.hex_11.Def_Formalism_LocalToGlobal_Columns_TiedGlMat
import Definitions.hex_f5.hex_e7.Def_Formalism_LocalToGlobal_Columns_RecLevelDiv
import Definitions.hex_51.hex_4d.Def_Formalism_LocalToGlobal_HermitianForms_FormsTied
import Definitions.hex_fd.hex_55.Def_Formalism_LocalToGlobal_Columns_TiedGlLev
import Theorems.hex_1a.hex_93.Thm_Formalism_L2_Col_gll_t_pos
import Theorems.hex_f9.hex_48.Thm_Formalism_L2_Col_gll_Nm
import Theorems.hex_af.hex_c9.Thm_Formalism_L2_Col_glm_InJ_false
import Theorems.hex_89.hex_a0.Thm_Formalism_L2_Col_glm_InJ_map
import Theorems.hex_65.hex_17.Thm_Formalism_L2_Col_rowTyG_sharp_H


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions (Ranks)
open Formalism.L2.Forms (InJ aOf skipOf fcOf)
variable {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m) {k' : Type} [Field k']
namespace Formalism.L2.Col
theorem _root_.solution (w : Pr.vGs) (e : (𝓞 X.E ⧸ w.1.asIdeal) ≃+* k')
    (M : GL (Fin (R.N R.m - 1)) (𝓞 X.E ⧸ w.1.asIdeal)) :
    M ∈ (rowTyG Ch (rPsharp Ch) w).H ↔
      InJ R.r R.t (fcOf R R.m) false ((M : Matrix (Fin (R.N R.m - 1)) (Fin (R.N R.m - 1)) (𝓞 X.E ⧸ w.1.asIdeal)).map e) := by
  have hf : fcOf R R.m = R.k := if_pos (by omega)
  rw [glm_InJ_map, hf, glm_InJ_false (j := R.m) (gll_t_pos R) (by rw [gll_Nm]; omega), rowTyG_sharp_H]
  rfl
end Formalism.L2.Col
