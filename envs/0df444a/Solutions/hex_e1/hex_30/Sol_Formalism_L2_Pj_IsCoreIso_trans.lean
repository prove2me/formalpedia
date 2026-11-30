-- Prove2me | solution 1 for Formalism.L2.Pj.IsCoreIso.trans
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:19:48.923153+00:00
-- url     : https://prove2.me/submissions/60574da0-c80b-46ab-8e88-b15b792e8224

import Definitions.hex_cc.hex_42.Def_Formalism_LocalToGlobal_ProjectiveLattices_XcLat
import Definitions.hex_a6.hex_7b.Def_Formalism_LocalToGlobal_ProjectiveLattices_MapRingEquivTransApply
import Theorems.hex_89.hex_c2.Thm_Formalism_L2_Pj_mapRingEquiv_trans_apply
import Theorems.hex_05.hex_58.Thm_Formalism_L2_Pj_comp_trans_eq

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
namespace IsCoreIso
theorem _root_.solution {T T' T'' : Core D} {h : LawsM T} {h' : LawsM T'} {h'' : LawsM T''} {j : ℕ}
    {fe : T.Q.c.F ≃+* T'.Q.c.F} {Φ : T.R j ≃+* T'.R j}
    {pl : HeightOneSpectrum (𝓞 T.Q.c.F) → HeightOneSpectrum (𝓞 T'.Q.c.F)}
    {fe' : T'.Q.c.F ≃+* T''.Q.c.F} {Φ' : T'.R j ≃+* T''.R j}
    {pl' : HeightOneSpectrum (𝓞 T'.Q.c.F) → HeightOneSpectrum (𝓞 T''.Q.c.F)}
    (A : IsCoreIso h h' j fe Φ pl) (B : IsCoreIso h' h'' j fe' Φ' pl') :
    IsCoreIso h h'' j (fe.trans fe') (Φ.trans Φ') (pl' ∘ pl) where
  fe_coe x := (B.fe_coe _).trans (A.fe_coe x)
  smul a f := by
    rw [RingEquiv.trans_apply, RingEquiv.trans_apply, A.smul, B.smul]
    rfl
  eO x := by rw [mapRingEquiv_trans_apply, B.eO, A.eO]
  pl_bij := B.pl_bij.comp A.pl_bij
  pl_mem la x := by rw [A.pl_mem, B.pl_mem, mapRingEquiv_trans_apply]; rfl
  pl_norm la := (B.pl_norm (pl la)).trans (A.pl_norm la)
  cusp w f := (A.cusp w f).trans (B.cusp w _)
  vals la v := (A.vals la v).trans (B.vals (pl la) _)
  sup w σ f hf := by
    rw [RingEquiv.trans_apply, B.sup w σ _ ((A.cusp w f).1 hf), A.sup w _ f hf, comp_trans_eq]
  l2 w σ f hf := by
    rw [RingEquiv.trans_apply, B.l2 w σ _ ((A.cusp w f).1 hf), A.l2 w _ f hf, comp_trans_eq]
end IsCoreIso
end Formalism.L2.Pj
