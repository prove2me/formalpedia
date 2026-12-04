-- Prove2me | solution 1 for Formalism.IndefR.FWT.FWTie.mem_MK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T13:10:12.834627+00:00
-- url     : https://prove2.me/submissions/75b32b45-85fa-4fbb-aa86-1dff5bb23121

import Definitions.hex_f1.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_FWTie
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Theorems.hex_83.hex_9d.Thm_Formalism_IndefR_Arith_FormsL_mem_MK
import Theorems.hex_2a.hex_7c.Thm_Formalism_L2_Pj_Core_nrmM_le_one_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Module
open Formalism Formalism.IndefR Formalism.IndefR.FWT
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Arith Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.L2.Pj
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
variable {T : CoreJ D} [Algebra T.Q.c.F D.what₂.LL] {R : RealDat D A T.Q.c.F} {κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)}
  {v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec}
namespace Formalism.IndefR.FWT
namespace FWTie
theorem _root_.solution (t : FWTie T R κ v₀) (i : Fin D.R.m) (f : Cu T κ i) :
    ((t.e i f : (R.FW i).WK) : Fin (R.nW i) → D.what₂.LL) ∈ (R.FW i).MK ↔
      ∀ la (y : T.PtM ((i : ℕ) + 1) la), 0 ≤ y.1 (f : T.R ((i : ℕ) + 1)) := by
  rw [FormsL.mem_MK]
  constructor
  · rintro ⟨_, h⟩ la y
    have h1 : (R.FW i).nrm la ((t.pt i la).symm y) (t.e i f) ≤ 1 := h la ((t.pt i la).symm y)
    rw [t.nrm_eq, Equiv.apply_symm_apply] at h1
    exact (T.nrmM_le_one_iff _ la y _).1 h1
  · intro h
    refine ⟨(t.e i f).2, fun la y => ?_⟩
    exact (t.nrm_eq i la y f).trans_le ((T.nrmM_le_one_iff _ la _ _).2 (h la _))
end FWTie
end Formalism.IndefR.FWT
