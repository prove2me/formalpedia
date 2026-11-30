-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.vGeK_cl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:44:41.81185+00:00
-- url     : https://prove2.me/submissions/c22d65dd-2643-4d57-b292-2f6cf140a2e2

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_34.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TheoremOfAlternateForm
import Theorems.hex_2b.hex_7a.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_frac_of_place
import Theorems.hex_c0.hex_60.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vGeK_mono
import Theorems.hex_1c.hex_9b.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vGeK_mul
import Theorems.hex_45.hex_2a.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vGeK_ppow
import Theorems.hex_d7.hex_e2.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vGeK_hsymm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (v : X.Pl) (m : ℕ → X.G.Kf) (hm : ∀ l ∈ Icc 1 X.mm, X.vEqK (m l) (X.vm v l)) (j : ℕ)
    (hj : j ≤ X.mm) (l : ℕ) :
    X.vGeK (X.cl v m j l) ((clExp X.t X.G.P.r (X.G.P.lam0 v) (X.w v) j l : ℤ) : ℝ) := by
  have hfr := frac_of_place X v
  unfold Sys.cl
  have h := vGeK_mul X hfr (vGeK_mul X hfr
    (vGeK_ppow X hfr (Nprime (X.G.P.lam0 v) (X.w v) j X.G.P.r - Nprime (X.G.P.lam0 v) (X.w v) j (X.G.P.r - l)))
    (vGeK_ppow X hfr (((X.G.P.n' v / 2 : ℕ) : ℤ) * l * ((NN X.G.P.m X.t j : ℤ) - 2 * X.G.P.r + l))))
    (vGeK_hsymm X v m hm j hj l)
  refine vGeK_mono X hfr (le_of_eq ?_) h
  unfold clExp
  push_cast
  ring
end Formalism.MainNotions.FormalGroupSystem.Pf
