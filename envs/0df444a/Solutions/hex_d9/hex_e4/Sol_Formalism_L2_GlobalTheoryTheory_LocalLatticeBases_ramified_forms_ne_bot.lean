-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.ramified_forms_ne_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:22:22.337202+00:00
-- url     : https://prove2.me/submissions/b7bdb5ea-511e-422f-b2bf-27f0b4212210

import Definitions.hex_17.hex_91.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_RamifiedRankEqFinrank
import Definitions.hex_34.hex_32.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_RamifiedMaxSlopeLe
import Definitions.hex_34.hex_41.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ClearDenominatorsLattice
import Definitions.hex_76.hex_6c.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_ExistsIntegerSmulMemOfSpanTop
import Theorems.hex_7e.hex_53.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_ramified_rank_mul
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions NumberField Matrix
variable (D : D7) (u : D.what₂.Word)
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution (M : FreeRankModel (D.mem u).A) (hT : 3 ≤ (D.mem u).A.T) (hd : 0 < D.duS u) :
    (D.mem u).A.Mram ≠ ⊥ := by
  intro h0
  have hdu : (D.mem u).A.du = 0 := by
    unfold ColumnsAtT.du; rw [h0, finrank_bot]
  have h := ramified_rank_mul (D.mem u).A M
  rw [hdu, zero_mul] at h
  have hpos : 0 < (D.duS u) * ((D.mem u).A.T - 2) ^ D.R.f := Nat.mul_pos hd (Nat.pow_pos (by omega))
  unfold D7.duS at hpos
  omega
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
