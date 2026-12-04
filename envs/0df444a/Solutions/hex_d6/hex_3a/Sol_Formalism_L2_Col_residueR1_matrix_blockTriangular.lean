-- Prove2me | solution 1 for Formalism.L2.Col.residueR1_matrix_blockTriangular
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:48:55.931861+00:00
-- url     : https://prove2.me/submissions/6b1e63f3-06c5-4bd7-a1b4-a3f48d90cd4d

import Definitions.hex_3b.hex_d1.Def_Formalism_LocalToGlobal_Columns_StdBasisFlagSubmoduleOfBlockTriangular
import Definitions.hex_a4.hex_cc.Def_Formalism_LocalToGlobal_Columns_BlockTriangularMulVecMemPartialFlag
import Theorems.hex_94.hex_00.Thm_Formalism_L2_Col_single_mem_partialFlag
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {k : Type} [CommRing k]
namespace Formalism.L2.Col
theorem _root_.solution {n c : ℕ} {ρ : (Fin (n + c) → k) ≃ₗ[k] (Fin (n + c) → k)} (hρ : Loc.R1cond k n c ρ) :
    (ob2rMat ρ).BlockTriangular (ob2rGam n) := by
  intro l s hls
  unfold ob2rGam at hls
  have hm := hρ.1 (if s.1 < n then 0 else s.1 - n + 1) _ (single_mem_partialFlag s (by split_ifs <;> omega))
  exact hm l (by show ¬ l.1 < n + _; split_ifs at hls ⊢ <;> omega)
end Formalism.L2.Col
