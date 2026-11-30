-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.Cnt.edge_down_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:56:00.148465+00:00
-- url     : https://prove2.me/submissions/1ca0810d-43aa-444e-9deb-647934c252d4

import Definitions.hex_3f.hex_e3.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_IsLatticeBetween
import Definitions.hex_37.hex_f5.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_SmulMemLatOf
import Theorems.hex_7d.hex_35.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Cnt_LatOf_le
import Theorems.hex_c7.hex_41.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Cnt_smul_mem_LatOf
import Theorems.hex_95.hex_6a.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Cnt_LatOf_lattice
import Theorems.hex_98.hex_29.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Cnt_card_down

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf Formalism.MainNotions.FormalGroupSystem.Pf.Cnt
open Formalism.MainNotions.G
variable {W Qq F : Type} [CommRing W] [Field Qq] [Algebra W Qq] [Field F] [Algebra W F] {n : ℕ}
variable {π : W}
variable [IsDomain W] [IsPrincipalIdealRing W] [IsFractionRing W Qq]
namespace Formalism.MainNotions.FormalGroupSystem.Pf.Cnt
theorem _root_.solution (p n' i : ℕ) (h : Res (p : W) F) (hq : Nat.card F = p ^ n') (hq1 : 2 ≤ p ^ n')
    (g : Matrix (Fin n) (Fin n) Qq) (hg : IsUnit g.det) (U : Submodule F (Fin n → F)) :
    IsEdge p n' i ⟨LatOf (W := W) g U, colSpan W g⟩ ↔ Module.finrank F U + i = n := by
  have hsum := Submodule.finrank_quotient_add_finrank U
  rw [Module.finrank_fin_fun] at hsum
  have hc := card_down h g hg U
  rw [hq] at hc
  constructor
  · intro hE
    have h5 := hE.2.2.2.2
    rw [hc, pow_mul] at h5
    have := Nat.pow_right_injective hq1 h5
    omega
  · intro hi
    refine ⟨LatOf_lattice h g hg U, ⟨g, hg, rfl⟩, LatOf_le g U, smul_mem_LatOf h g hg U, ?_⟩
    rw [hc, pow_mul]
    congr 1
    omega
end Formalism.MainNotions.FormalGroupSystem.Pf.Cnt
