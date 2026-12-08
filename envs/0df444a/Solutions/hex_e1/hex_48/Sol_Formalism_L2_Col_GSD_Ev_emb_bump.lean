-- Prove2me | solution 1 for Formalism.L2.Col.GSD.Ev.emb_bump
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T06:39:19.033765+00:00
-- url     : https://prove2.me/submissions/74cec984-3cd1-498b-b0db-29ae57d2b9ff

import Definitions.hex_56.hex_9d.Def_Formalism_LocalToGlobal_Columns_TiedVal
import Definitions.hex_8c.hex_ea.Def_Formalism_LocalToGlobal_Columns_TiedValFi
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_d5.hex_c8.Thm_Formalism_L2_Col_GFam_resOf_apply
import Theorems.hex_ab.hex_82.Thm_Formalism_L2_Col_GSD_resOf_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.L2.Forms
open Formalism.L2.Col.GSD Formalism.L2.Col.GSD.Ev
variable {K : Type} [Field K] [NumberField K] [StarRing K] {S : GSD K} {σ : K →+* ℂ} (E : S.Ev σ)
open Classical
namespace Formalism.L2.Col.GSD.Ev
theorem _root_.solution (h : S.Ok) (c : S.Cl) (v : S.V) (c' : S.Cl) :
    E.emb (bump h c v) c' = if c' = c then E.ev (avg h c v) else 0 := by
  rw [emb_apply, ← S.resOf_apply h S.outSec, bump, LinearEquiv.apply_symm_apply]
  show E.ev ((Pi.single c (avg h c v) : S.Cl → S.V) c') = _
  by_cases hc : c' = c
  · subst hc
    rw [Pi.single_eq_same, if_pos rfl]
  · rw [Pi.single_eq_of_ne hc, if_neg hc, map_zero]
end Formalism.L2.Col.GSD.Ev
