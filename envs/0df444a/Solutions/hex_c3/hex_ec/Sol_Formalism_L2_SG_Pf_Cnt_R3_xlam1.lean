-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Cnt.R3.xlam1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T08:00:42.594846+00:00
-- url     : https://prove2.me/submissions/8e640ee2-032a-42e4-8883-7b5e4a4c4cb6

import Definitions.hex_21.hex_6f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_SecondFlagXsLeBigBlock
import Definitions.hex_34.hex_77.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_CoeffOfSpan
import Theorems.hex_99.hex_a9.Thm_Formalism_L2_SG_Pf_Cnt_R3_u3
import Theorems.hex_59.hex_a0.Thm_Formalism_L2_SG_Pf_Cnt_R3_v3
import Theorems.hex_93.hex_53.Thm_Formalism_L2_SG_Pf_Cnt_R3_mem_BB_of
import Theorems.hex_52.hex_a5.Thm_Formalism_L2_SG_Pf_Cnt_R3_BB_le_Lam
import Theorems.hex_ba.hex_c2.Thm_Formalism_L2_SG_Pf_Cnt_R3_loc_cases
import Theorems.hex_7d.hex_4d.Thm_Formalism_L2_SG_Pf_Cnt_R3_XS_le_X
import Theorems.hex_1c.hex_09.Thm_Formalism_L2_SG_Pf_Cnt_R3_e_mem_XS
import Theorems.hex_60.hex_b3.Thm_Formalism_L2_SG_Pf_Cnt_R3_second_flag_x_le_pair_span
import Theorems.hex_52.hex_6c.Thm_Formalism_L2_SG_Pf_Cnt_R3_second_flag_xs_le_big_block
import Theorems.hex_db.hex_90.Thm_Formalism_L2_SG_Pf_mem_of_forall_prime


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module IsDedekindDomain Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.CntLocal
open Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Cnt Formalism.L2.SG.Pf.Cnt.R3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} {T T' : D.host.E} {F0 : FlagG (VS D) D.R.rS T} {F' : LFlag (VS D) D.R.rS T'}
variable (hw : LinearIndependent D.host.E (Sum.elim F0.fvec F'.fl.fvec))
include hw
variable {Λ : Submodule (𝓞 D.host.E) (VS D).V}
  (hB : Λ ⊓ (UPair D F0 F').restrictScalars (𝓞 D.host.E) = BB D F0 F')
include hB
namespace Formalism.L2.SG.Pf.Cnt.R3
theorem _root_.solution : XLam Λ F' = XS D F'.fl := by
  apply le_antisymm
  · rintro v ⟨hvΛ, hvX⟩
    have hvX' : v ∈ F'.fl.X := hvX
    have hvB := mem_BB_of hw hB hvΛ (second_flag_x_le_pair_span D F0 F' hvX')
    apply Formalism.L2.SG.Pf.mem_of_forall_prime
    intro P
    by_cases hg : ((gS D : ℕ) : 𝓞 D.host.E) ∈ P.asIdeal
    · obtain ⟨s, hs, hsv⟩ := (loc_cases hw hB hvB P).1 hg
      refine ⟨s, hs, ?_⟩
      have h2 := u3 hw hsv (F'.fl.X.smul_of_tower_mem s hvX')
      exact (Submodule.span_le.2 (by rintro _ ⟨a, rfl⟩; exact e_mem_XS D F'.fl a)) h2
    · obtain ⟨s, hs, hsv⟩ := (loc_cases hw hB hvB P).2 hg
      exact ⟨s, hs, v3 hw (F'.fl.X.smul_of_tower_mem s hvX') hsv⟩
  · intro v hv
    exact ⟨BB_le_Lam hw hB (second_flag_xs_le_big_block D F0 F' hv), XS_le_X D F'.fl hv⟩
end Formalism.L2.SG.Pf.Cnt.R3
