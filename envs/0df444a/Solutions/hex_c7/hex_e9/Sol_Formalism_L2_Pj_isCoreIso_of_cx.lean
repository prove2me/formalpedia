-- Prove2me | solution 1 for Formalism.L2.Pj.isCoreIso_of_cx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:18:30.561773+00:00
-- url     : https://prove2.me/submissions/b52ee446-33de-4305-9c8b-88ce27bf3c4d

import Definitions.hex_cc.hex_42.Def_Formalism_LocalToGlobal_ProjectiveLattices_XcLat
import Definitions.hex_a6.hex_7b.Def_Formalism_LocalToGlobal_ProjectiveLattices_MapRingEquivTransApply
import Theorems.hex_64.hex_6f.Thm_Formalism_L2_Pj_mapRingEquiv_refl_apply
import Theorems.hex_cd.hex_ab.Thm_Formalism_L2_Pj_comp_refl_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions MeasureTheory
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.L2.Pj
theorem _root_.solution (hc : CxIndep D) (T : Core D) (U : ∀ j (σ : T.Q.c.F →+* ℂ), Unf (T.Q.Xo j) T.Q.c σ D.R.r)
    (V : ℕ → (T.Q.c.F →+* ℂ) → HSp D) (dict : ∀ j σ, GA D (V j σ) → Σ k, Frame ((U j σ).X k).Ψ D.R.r)
    (mu : ∀ j σ, GA D (V j σ) → ℂ) (Kf : ∀ j σ, Subgroup (GA D (V j σ))) (h : LawsM T)
    (h' : LawsM { T with U := U, V := V, dict := dict, mu := mu, Kf := Kf }) (j : ℕ) (hj : InR D j) :
    IsCoreIso h h' j (RingEquiv.refl _) (RingEquiv.refl _) id where
  fe_coe _ := rfl
  smul _ _ := rfl
  eO x := by rw [mapRingEquiv_refl_apply]
  pl_bij := Function.bijective_id
  pl_mem la x := by rw [mapRingEquiv_refl_apply]; rfl
  pl_norm _ := rfl
  cusp w f := by rw [(hc T U V dict mu Kf h h' j hj w).1]; rfl
  vals _ _ := Iff.rfl
  sup w σ f hf := by rw [comp_refl_eq]; exact ((hc T U V dict mu Kf h h' j hj w).2 σ f hf).1.symm
  l2 w σ f hf := by rw [comp_refl_eq]; exact ((hc T U V dict mu Kf h h' j hj w).2 σ f hf).2.symm
end Formalism.L2.Pj
