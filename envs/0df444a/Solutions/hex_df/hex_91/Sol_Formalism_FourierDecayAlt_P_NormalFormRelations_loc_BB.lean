-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NormalFormRelations.loc_BB
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:28:44.748516+00:00
-- url     : https://prove2.me/submissions/047d3acf-26e2-4389-8971-2bef8047cc17

import Theorems.hex_90.hex_c9.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_cD
import Theorems.hex_99.hex_7b.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_cDbi
import Theorems.hex_85.hex_d3.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_cDb
import Theorems.hex_62.hex_8c.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_cDi
import Theorems.hex_c0.hex_5b.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_cDr
import Theorems.hex_22.hex_82.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_cDrb
import Theorems.hex_7e.hex_da.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_cDri
import Theorems.hex_dc.hex_24.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_cDrbi
import Theorems.hex_43.hex_d1.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_loc_fns
import Theorems.hex_7f.hex_9c.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_loc_central
import Theorems.hex_88.hex_06.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_kap_central
import Theorems.hex_b8.hex_cd.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_SS_central
import Theorems.hex_34.hex_9f.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_model_star_D
import Definitions.hex_70.hex_fc.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_NFModel
import Definitions.hex_5d.hex_fc.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_ModelLoc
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

theorem solution (hM : MA.IsModelLevel P (MA.DQ P) L) {b : MA.A P (MA.DQ P)} (hb : b ∈ BB P L) : b ∈ locAlg P := by
  have hDr : L.Dr ∈ locAlg P := loc_fns hM (cDr L)
  have hDrb : L.Drb ∈ locAlg P := loc_fns hM (cDrb L)
  have hDri : L.Dri ∈ locAlg P := loc_fns hM (cDri L)
  have hDrbi : L.Drbi ∈ locAlg P := loc_fns hM (cDrbi L)
  have hs := model_star_D hM
  have hstarDrb : star L.Drb = L.Dr := by
    rw [← hs.1, star_star]
  have hgen : MA.bddSet P L ⊆ (locAlg P : Set (MA.A P (MA.DQ P))) := by
    intro a ha
    rcases ha with ((ha | ha) | ha) | ha
    · rcases ha with rfl | rfl | rfl | rfl
      · exact loc_fns hM (Subring.subset_closure (by simp [LevelData.fns]))
      · exact loc_fns hM (Subring.subset_closure (by simp [LevelData.fns]))
      · exact (locAlg P).mul_mem (loc_fns hM (cD L)) (loc_fns hM (cDbi L))
      · exact (locAlg P).mul_mem (loc_fns hM (cDb L)) (loc_fns hM (cDi L))
    · rcases ha with ⟨f, rfl⟩
      exact loc_central _ (kap_central (P := P) f)
    · rcases ha with ⟨i, _hi, rfl⟩
      exact (locAlg P).mul_mem ((locAlg P).mul_mem hDrb hDri)
        (loc_central _ (SS_central (P := P) i))
    · rcases ha with ⟨i, _hi, rfl⟩
      have hstarSS : star (MA.SS P (MA.DQ P) i) ∈ locAlg P := by
        apply loc_central
        intro u v
        rcases SS_central (P := P) i v u with ⟨z, hz⟩
        refine ⟨star z, ?_⟩
        change star (MA.SS P (MA.DQ P) i v u) = algebraMap ℂ _ (star z)
        rw [hz]
        simp only [Algebra.algebraMap_eq_smul_one, star_smul, star_one]
      change star (L.Drb * L.Dri * MA.SS P (MA.DQ P) i) ∈ locAlg P
      rw [star_mul, star_mul, hs.2, hstarDrb]
      exact (locAlg P).mul_mem hstarSS ((locAlg P).mul_mem hDrbi hDr)
  exact (show BB P L ≤ locAlg P from Algebra.adjoin_le hgen) hb

end
