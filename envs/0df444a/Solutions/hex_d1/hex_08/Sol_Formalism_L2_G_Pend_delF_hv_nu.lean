-- Prove2me | solution 1 for Formalism.L2.G.Pend.delF_hv_nu
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:33:31.341716+00:00
-- url     : https://prove2.me/submissions/4857dd9f-49e0-4ee4-9199-c63c09a77f16

import Definitions.hex_06.hex_4a.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DetYtMatNeZero
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_c5.hex_e1.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_CardFilterValLt
import Theorems.hex_1f.hex_99.Thm_Formalism_L2_G_Pend_cMu_toNat
import Theorems.hex_91.hex_f9.Thm_Formalism_L2_G_Pend_colHt_le
import Theorems.hex_35.hex_41.Thm_Formalism_L2_G_Pend_delF_apply
import Theorems.hex_5c.hex_16.Thm_Formalism_L2_G_Pend_odd_block
import Theorems.hex_d0.hex_fc.Thm_Formalism_L2_G_Pend_polDel_prod
import Theorems.hex_fb.hex_4c.Thm_Formalism_L2_G_Pend_subD_hvEven
import Theorems.hex_4c.hex_9c.Thm_Formalism_L2_G_Pend_sum_colHt
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
noncomputable section
namespace Formalism.L2.G.Pend
section Mat
variable {R : Type*} [CommRing R]
theorem map_catM {S : Type*} [CommRing S] (f : R →+* S) {n : ℕ} (l : ℕ) (A : Matrix (Fin n) (Fin n) R)
    (x : Fin n → ℕ → R) : (catM l A x).map f = catM l (A.map f) (fun a i => f (x a i)) := by
  ext a t
  simp only [Matrix.map_apply, catM]
  split_ifs <;> rfl
end Mat
end Formalism.L2.G.Pend
end
end
section
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
noncomputable section
namespace Formalism.L2.G.Pend
section Hv
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Kc : Type) [Field Kc] [Algebra X.G.Kf Kc]
theorem idxJ_idxI (j : ℕ) (x : YI X j) : idxJ X j (idxI X j x) = x := by
  cases j <;> rfl
end Hv
end Formalism.L2.G.Pend
end
end
section
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
noncomputable section
namespace Formalism.L2.G.Pend
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
variable (Kc : Type) [Field Kc] [Algebra X.G.Kf Kc]
theorem subD_X (j : ℕ) (x : Σ v : Fin (X.Fl.Pj j).nV,
    Fin ((X.Fl.Pj j).n' v) × (Fin ((X.Fl.Pj j).m + 1) × Fin ((X.Fl.Pj j).m + 1))) :
    subD X Kc j (MvPolynomial.X x) =
      ySub X Kc j (idxJ X j x).1 (idxJ X j x).2.1 (idxJ X j x).2.2.1 (idxJ X j x).2.2.2 := by
  unfold subD
  rw [MvPolynomial.aeval_X]
end Formalism.L2.G.Pend
end
end
section
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
noncomputable section
namespace Formalism.L2.G.Pend
section Hv
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Kc : Type) [Field Kc] [Algebra X.G.Kf Kc]
theorem subD_yL (j : ℕ) (v : X.Pl) (s : Fin (X.G.P.n' v)) :
    (yL X j v s).map (subD X Kc j) = ySub X Kc j v s := by
  ext a t
  simp only [Matrix.map_apply, yL]
  rw [subD_X, idxJ_idxI]
end Hv
end Formalism.L2.G.Pend
end
end
section
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
noncomputable section
namespace Formalism.L2.G.Pend
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
variable (Kc : Type) [Field Kc] [Algebra X.G.Kf Kc]
theorem ySub_odd (j : ℕ) (v : X.Pl) (s : Fin (X.G.P.n' v)) (h : IsOddPos s) :
    ySub X Kc j v s = (YtMat X Kc j v s).adjugate := by
  simp only [ySub, if_pos h]
end Formalism.L2.G.Pend
end
end
section
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
noncomputable section
namespace Formalism.L2.G.Pend
section Hv
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Kc : Type) [Field Kc] [Algebra X.G.Kf Kc]
theorem subD_hvOdd (j : ℕ) (v : X.Pl) (s : Fin (X.G.P.n' v)) (hs : IsOddPos s)
    (x : Fin (NN X.G.P.m X.t j) → ℕ → X.G.Kf) (c : ℕ) (h : Fin c → ℕ) :
    subD X Kc j (hvOdd X j v s x c h) =
      ∏ k, (catM (h k) (YtMat X Kc j v s).adjugate fun a i => algebraMap X.G.Kf (DA X Kc j) (x a i)).det := by
  unfold hvOdd
  rw [map_prod]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [AlgHom.map_det]
  congr 1
  have := map_catM (subD X Kc j : (X.Pj j).Xsp →+* DA X Kc j) (h k) (yL X j v s) fun a i => MvPolynomial.C (x a i)
  rw [show (subD X Kc j).mapMatrix (catM (h k) (yL X j v s) fun a i => MvPolynomial.C (x a i)) =
    (catM (h k) (yL X j v s) fun a i => MvPolynomial.C (x a i)).map (subD X Kc j : (X.Pj j).Xsp →+* DA X Kc j) from rfl,
    this]
  congr 1
  · exact (subD_yL X Kc j v s).trans (ySub_odd X Kc j v s hs)
  · funext a i
    exact (subD X Kc j).commutes (x a i)
end Hv
end Formalism.L2.G.Pend
end
end
section
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
noncomputable section
namespace Formalism.L2.G.Pend
section Hv
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Kc : Type) [Field Kc] [Algebra X.G.Kf Kc]
theorem polDel_hv (j : ℕ) (x : ∀ v : X.Pl, Fin (X.G.P.n' v) → Fin (NN X.G.P.m X.t j) → ℕ → X.G.Kf)
    (c : ∀ v : X.Pl, Fin (X.G.P.n' v) → ℕ) (h : ∀ (v : X.Pl) (s : Fin (X.G.P.n' v)), Fin (c v s) → ℕ)
    (Ge : ∀ v : X.Pl, Fin (X.G.P.n' v) → (X.Pj j).Xsp)
    (hh : ∀ v s, IsOddPos s → ∀ k, h v s k ≤ NN X.G.P.m X.t j)
    (hc : ∀ v s, IsOddPos s → (c v s : ℤ) = cMu X j v s)
    (hs : ∀ v s, IsOddPos s → ((∑ k, h v s k : ℕ) : ℤ) = szMu X j v s) :
    polDel X Kc j (∏ v, ∏ s, if IsOddPos s then hvOdd X j v s (x v s) (c v s) (h v s) else Ge v s) =
      ∏ v, ∏ s, if IsOddPos s then hvOdd' X Kc j v s (x v s) (c v s) (h v s)
        else subD X Kc j (Ge v s) * (dyMat X Kc j v s).det ^ (X.nuv v (j + 1) s (NN X.G.P.m X.t j)).toNat := by
  apply polDel_prod
  intro v s
  unfold numB denB
  by_cases ho : IsOddPos s
  · rw [if_pos ho, if_pos ho, if_pos ho, if_pos ho, subD_hvOdd X Kc j v s ho]
    exact odd_block X Kc j v s _ (c v s) (h v s) (hh v s ho) (hc v s ho) (hs v s ho)
  · rw [if_neg ho, if_neg ho, if_neg ho, if_neg ho, one_mul]
end Hv
end Formalism.L2.G.Pend
end
end
section
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
noncomputable section
namespace Formalism.L2.G.Pend
section Rule
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Kc : Type) [Field Kc] [Algebra X.G.Kf Kc]
theorem polDel_hv_nu (j : ℕ) (x : ∀ v : X.Pl, Fin (X.G.P.n' v) → Fin (NN X.G.P.m X.t j) → ℕ → X.G.Kf)
    (c : ∀ v : X.Pl, Fin (X.G.P.n' v) → ℕ) (h : ∀ (v : X.Pl) (s : Fin (X.G.P.n' v)), Fin (c v s) → ℕ)
    (hh : ∀ v s k, h v s k ≤ NN X.G.P.m X.t j) :
    polDel X Kc j (∏ v, ∏ s, if IsOddPos s
        then hvOdd X j v s (x v s) (cMu X j v s).toNat (fun k => X.colHt v (j + 1) s k.val)
        else hvEven X j v s (x v s) (c v s) (h v s) (hh v s)) =
      ∏ v, ∏ s, if IsOddPos s
        then hvOdd' X Kc j v s (x v s) (cMu X j v s).toNat (fun k => X.colHt v (j + 1) s k.val)
        else hvEven' X Kc j v s (x v s) (c v s) (h v s) (hh v s) *
          (dyMat X Kc j v s).det ^ (X.nuv v (j + 1) s (NN X.G.P.m X.t j)).toNat := by
  have key := polDel_hv X Kc j x (fun v s => (cMu X j v s).toNat) (fun v s k => X.colHt v (j + 1) s k.val)
    (fun v s => hvEven X j v s (x v s) (c v s) (h v s) (hh v s))
    (fun v s _ k => colHt_le X v j s k.val) (fun v s _ => cMu_toNat X v j s) (fun v s _ => sum_colHt X v j s)
  rw [key]
  refine Finset.prod_congr rfl fun v _ => Finset.prod_congr rfl fun s _ => ?_
  by_cases ho : IsOddPos s
  · rw [if_pos ho, if_pos ho]
  · rw [if_neg ho, if_neg ho, subD_hvEven X Kc j v s ho]
end Rule
end Formalism.L2.G.Pend
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Kc : Type) [Field Kc] [Algebra X.G.Kf Kc]
theorem solution (j : ℕ) (x : ∀ v : X.Pl, Fin (X.G.P.n' v) → Fin (NN X.G.P.m X.t j) → ℕ → X.G.Kf)
    (c : ∀ v : X.Pl, Fin (X.G.P.n' v) → ℕ) (h : ∀ (v : X.Pl) (s : Fin (X.G.P.n' v)), Fin (c v s) → ℕ)
    (hh : ∀ v s k, h v s k ≤ NN X.G.P.m X.t j) (f : MvPowerSeries (X.ZA j) Kc) :
    delF X Kc j (∏ v, ∏ s, if IsOddPos s
        then hvOdd X j v s (x v s) (cMu X j v s).toNat (fun k => X.colHt v (j + 1) s k.val)
        else hvEven X j v s (x v s) (c v s) (h v s) (hh v s)) f =
      pairD X Kc j (∏ v, ∏ s, if IsOddPos s
        then hvOdd' X Kc j v s (x v s) (cMu X j v s).toNat (fun k => X.colHt v (j + 1) s k.val)
        else hvEven' X Kc j v s (x v s) (c v s) (h v s) (hh v s) *
          (dyMat X Kc j v s).det ^ (X.nuv v (j + 1) s (NN X.G.P.m X.t j)).toNat) f := by
  rw [delF_apply, polDel_hv_nu]
