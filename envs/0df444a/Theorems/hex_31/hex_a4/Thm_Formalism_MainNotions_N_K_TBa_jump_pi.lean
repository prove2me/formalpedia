-- Prove2me | Theorems.hex_31.hex_a4.Thm_Formalism_MainNotions_N_K_TBa_jump_pi
-- name    : Formalism.MainNotions.N.K.TBa.jump_pi
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T18:53:39.832859+00:00
-- url     : https://prove2.me/theorems/31a4e603-74c4-531d-96a6-90eb20b2ecf3
-- title:
--   TBa: jump pi
-- statement:
--   The TBa construction uses the jump pi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/YtTargetOf.lean#L129-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/YtTargetOf.lean#L129-L143

import Definitions.hex_f5.hex_13.Def_Formalism_AdmissibleDesigns_YtRepZero
import Definitions.hex_ce.hex_71.Def_Formalism_AdmissibleDesigns_YtTargetOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.TBa
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Formalism.WeaklyAdmissibleFiltrations Formalism.NG Formalism.RepresentationBoundsCohomology.BR
open Formalism.MainNotions Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N.K.TB Formalism.MainNotions.N.KHf
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i)
  (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i))) (π : D.nd.X i)
  (Dd : Formalism.RepresentationBoundsCohomology.ringDataObjects.RingData (D.nd.O i) (D.nd.X i) (Fin D.R.nV) (GE D.nd) D.R.t (Formalism.MainNotions.N.RepresentationBoundsCohomology.blk D.R))
variable {i dc r Dd}
variable (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i)))

theorem Formalism.MainNotions.N.K.TBa.jump_pi (hF : TruncatedSeriesCountingIdentities.FontaineAtPlacesOverL i) (hG2 : TruncatedSeriesCountingIdentities.admG2 i r ρ π) {w : HeightOneSpectrum (𝓞 D.host.E)}
    (hw : w ∈ placesOver D.host.E (D.nd.l i)) (hc : MsContW i r hw) (x : D.nd.X i) (τ) (a : ℤ)
    (hx : IsJumpV (Br.PD D.loc D.nbr i w hw) (matRep (MsW i r hw x)) τ a) :
    IsJumpV (Br.PD D.loc D.nbr i w hw) (matRep (MsW i r hw π)) τ a := by sorry
