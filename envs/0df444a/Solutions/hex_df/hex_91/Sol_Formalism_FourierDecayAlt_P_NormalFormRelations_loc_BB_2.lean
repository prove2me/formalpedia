-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.NormalFormRelations.loc_BB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T18:24:03.04621+00:00
-- url     : https://prove2.me/submissions/5bb93413-c370-4475-a5f6-05d8c5391d27

import Definitions.hex_70.hex_fc.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_NFModel
import Definitions.hex_5d.hex_fc.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_ModelLoc
import Theorems.hex_7f.hex_9c.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_loc_central
import Theorems.hex_43.hex_d1.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_loc_fns
import Theorems.hex_b8.hex_cd.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_SS_central
import Theorems.hex_90.hex_c9.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_cD
import Theorems.hex_85.hex_d3.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_cDb
import Theorems.hex_99.hex_7b.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_cDbi
import Theorems.hex_62.hex_8c.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_cDi
import Theorems.hex_c0.hex_5b.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_cDr
import Theorems.hex_22.hex_82.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_cDrb
import Theorems.hex_dc.hex_24.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_cDrbi
import Theorems.hex_7e.hex_da.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_cDri
import Theorems.hex_88.hex_06.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_kap_central
import Theorems.hex_34.hex_9f.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_model_star_D
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_56.hex_09.Thm_P2M_Formalism_FourierDecayAlt_P_NormalFormRelations_c_bi_52420d90a496
import Theorems.hex_16.hex_29.Thm_P2M_Formalism_FourierDecayAlt_P_NormalFormRelations_c_i_15c4c5409a38


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NormalFormRelations
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr
noncomputable section
variable {P : M.Par}
variable {L : LevelData (MA.A P (MA.DQ P)) P.r}
namespace Formalism.FourierDecayAlt.P.NormalFormRelations
theorem _root_.solution (hM : MA.IsModelLevel P (MA.DQ P) L) {b : MA.A P (MA.DQ P)} (hb : b ∈ BB P L) : b ∈ locAlg P := by
  have F := fun {f} (hf : f ∈ Subring.closure L.fns) => loc_fns hM hf
  refine (Algebra.adjoin_le (S := locAlg P) fun x hx => ?_) hb
  rcases hx with (((hx | ⟨g, rfl⟩) | ⟨i, -, rfl⟩) | ⟨i, -, rfl⟩)
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact F (cζi L)
    · exact F (cζbi L)
    · exact mul_mem (F (cD L)) (F (cDbi L))
    · exact mul_mem (F (cDb L)) (F (cDi L))
  · exact loc_central _ (kap_central g)
  · exact mul_mem (mul_mem (F (cDrb L)) (F (cDri L))) (loc_central _ (SS_central i))
  · show star (L.Drb * L.Dri * MA.SS P (MA.DQ P) i) ∈ locAlg P
    obtain ⟨d1, d2⟩ := model_star_D hM
    have d1' : star L.Drb = L.Dr := by rw [← d1, star_star]
    rw [star_mul, star_mul, d2, d1']
    refine mul_mem (loc_central _ fun a b => ?_) (mul_mem (F (cDrbi L)) (F (cDr L)))
    obtain ⟨z, hz⟩ := SS_central (P := P) i b a
    exact ⟨star z, by rw [Matrix.star_apply, hz, algebraMap_star_comm]⟩
end Formalism.FourierDecayAlt.P.NormalFormRelations
