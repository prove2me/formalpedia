-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.IAT.upLatLoc0_of
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:05:57.459225+00:00
-- url     : https://prove2.me/submissions/577dfb12-d1b0-4a3d-8a8d-14693debd0bb

import Definitions.hex_7c.hex_c8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_IntInvOfLoc
import Definitions.hex_6c.hex_11.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_UpLatLoc0Of
import Theorems.hex_fd.hex_e0.Thm_PI_UnitaryGroupMassFormula_IAT_intInv_of_loc
import Theorems.hex_47.hex_4e.Thm_PI_UnitaryGroupMassFormula_IAT_up_smul_mem
import Theorems.hex_db.hex_ea.Thm_P2M_PI_UnitaryGroupMassFormula_IAT_le_locP__854eee098e02
import Theorems.hex_56.hex_bb.Thm_P2M_PI_UnitaryGroupMassFormula_IAT_localization_mono__8291ed817b1d
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Ideal Matrix IsDedekindDomain
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.IAT
open Formalism.BasicNotions Formalism.L2.Forms Formalism.L2.Host Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.UG
variable {D : D7} {u : D.what₂.Word}
theorem solution (T : Forms0 D u) (hA : AwayLat0 T) : UpLatLoc0 T := by
  intro w hw hs v c z hz γ η κ h1 h2 h3 h4 B B₂ B' hB hB₂ hB' τ
  by_cases hτ : τ = (D.fm u).tauOf w v
  · subst hτ
    rw [if_pos rfl]
    refine intInv_of_loc T.atT w hw hs v B' B γ.1 hB' hB ?_ ?_
    · calc Ld D u 0 (Nat.zero_le _) c ≤ Formalism.HermitianLatticesTheory.localization₂ (T.atT.Pv v) (Ld D u 0 (Nat.zero_le _) c) := le_locP' (T.atT.Pv v) _
        _ = Formalism.HermitianLatticesTheory.localization₂ (T.atT.Pv v)
            (mulLat γ.1.1 (clsCrd D u 0 (Nat.zero_le _) ((D.fm u).up 0 v c (T.lv0.pr v c z)))) := h3.symm
        _ ≤ _ := localization_mono' _ (Submodule.map_mono le_sup_left)
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hx
      obtain ⟨y1, hy1, y2, hy2, rfl⟩ := Submodule.mem_sup.1 hy
      simp only [LinearMap.coe_restrictScalars, Matrix.mulVecLin_apply, Matrix.mulVec_add]
      refine add_mem ?_ ?_
      · have hm : γ.1.1 *ᵥ y1 ∈ mulLat γ.1.1 (clsCrd D u 0 (Nat.zero_le _) ((D.fm u).up 0 v c (T.lv0.pr v c z))) :=
          Submodule.mem_map_of_mem hy1
        rw [← h3]
        exact le_locP' (T.atT.Pv v) _ hm
      · refine Submodule.smul_induction_on (p := fun y => γ.1.1 *ᵥ y ∈
            Formalism.HermitianLatticesTheory.localization₂ (T.atT.Pv v) (Ld D u 0 (Nat.zero_le _) c)) hy2 (fun p hp l hl => ?_) (fun a b ha hb => ?_)
        · have hm : γ.1.1 *ᵥ l ∈ mulLat γ.1.1 (Ld D u 0 (Nat.zero_le _) ((D.fm u).up 0 v c (T.lv0.pr v c z))) :=
            Submodule.mem_map_of_mem hl
          have hm' := le_locP' (T.atT.Pv v) _ hm
          rw [h4] at hm'
          have e : γ.1.1 *ᵥ (p • l) = p • (γ.1.1 *ᵥ l) := by
            rw [← algebraMap_smul D.host.E p l, Matrix.mulVec_smul, algebraMap_smul]
          rw [e]
          exact up_smul_mem T.atT v _ z.1 z.2 p hp _ hm'
        · simp only [Matrix.mulVec_add]
          exact add_mem ha hb
  · obtain ⟨v', rfl⟩ := ((D.fm u).tauOf w).surjective τ
    have hvv : v' ≠ v := fun h => hτ (by rw [h])
    rw [if_neg hτ]
    have hE := hA v v' hvv c ((D.fm u).up 0 v c (T.lv0.pr v c z)) γ η κ h1 h2
    refine intInv_of_loc T.atT w hw hs v' B₂ B γ.1 hB₂ hB ?_ ?_
    · rw [hE]; exact le_locP' (T.atT.Pv v') _
    · rw [← hE]; exact le_locP' (T.atT.Pv v') _
