-- Prove2me | solution 1 for Formalism.L2.Pj.l2_independent_two_spaces
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:52:14.098324+00:00
-- url     : https://prove2.me/submissions/aa6c3bc3-88a4-448c-aa21-13e0cc5f38e8

import Definitions.hex_a6.hex_7b.Def_Formalism_LocalToGlobal_ProjectiveLattices_MapRingEquivTransApply
import Definitions.hex_2f.hex_ab.Def_Formalism_LocalToGlobal_ProjectiveLattices_InvProofs
import Theorems.hex_16.hex_26.Thm_Formalism_L2_Pj_levelK_unique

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
theorem _root_.solution (hL : L2Independence D) (Q : Par D) (j : ℕ) (U U' : ∀ σ : Q.c.F →+* ℂ, Unf (Q.Xo j) Q.c σ D.R.r)
    (hU : ∀ σ, GoodEmb Q.c σ → IsUnf (U σ)) (hU' : ∀ σ, GoodEmb Q.c σ → IsUnf (U' σ))
    (σ : Q.c.F →+* ℂ) (hσ : GoodEmb Q.c σ) (V1 V2 : HSp D) (hV1 : V1 = D.sp.W j) (hV2 : V2 = D.sp.W j)
    (Kf1 : Subgroup (GA D V1)) (Kf2 : Subgroup (GA D V2))
    (hK1 : IsLevelK V1 (D.host.g 0 * D.host.g 1) Kf1) (hK2 : IsLevelK V2 (D.host.g 0 * D.host.g 1) Kf2)
    (hF : FinVol V1)
    (dict : GA D V1 → Σ k, Frame ((U σ).X k).Ψ D.R.r) (dict' : GA D V2 → Σ k, Frame ((U' σ).X k).Ψ D.R.r)
    (mu : GA D V1 → ℂ) (mu' : GA D V2 → ℂ)
    (hd : ∃ th hr, (∀ k τ, Formalism.MainNotions.StandardLattice.IsInfEmb τ.1 (th k τ)) ∧ DictIsUnif V1 dict Kf1 th hr)
    (hd' : ∃ th hr, (∀ k τ, Formalism.MainNotions.StandardLattice.IsInfEmb τ.1 (th k τ)) ∧ DictIsUnif V2 dict' Kf2 th hr)
    (hm : MuUnit V1 dict mu) (hm' : MuUnit V2 dict' mu') (hc : Continuous mu) (hc' : Continuous mu')
    (a : (D.host.E →+* ℂ) × ℕ → ℕ) (n : ℕ) (hdom : Dom a n)
    (hl : JMemL2 V1 σ (rdC U σ a n) dict mu) (hl' : JMemL2 V2 σ (rdC U' σ a n) dict' mu')
    (f : Rul (Q.Xo j) Q.c) (hf : f ∈ cusp (Q.Xo j) Q.c U a n) (hf' : f ∈ cusp (Q.Xo j) Q.c U' a n) :
    l2C U σ V1 dict mu (xiR D) a n hl f = l2C U' σ V2 dict' mu' (xiR D) a n hl' f := by
  subst hV1
  subst hV2
  obtain rfl := levelK_unique hK1 hK2
  exact hL Q j U U' hU hU' σ hσ _ rfl Kf1 hK1 hF dict dict' mu mu' hd hd' hm hm' hc hc' a n hdom hl hl' f hf hf'
end Formalism.L2.Pj
