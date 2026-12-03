-- Prove2me | Theorems.hex_1d.hex_0c.Thm_P2M_Formalism_MainNotions_N_K_TBb_eW_inert__bff64bc69cb9
-- name    : P2M_Formalism_MainNotions_N_K_TBb_eW_inert__bff64bc69cb9
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T18:57:52.169884+00:00
-- url     : https://prove2.me/theorems/1d0c873f-6ae2-5518-a04c-8a738a010b0f
-- title:
--   P2 M Formalism Main Notions N K TBb e W inert  bff64bc69cb9: P2 M Formalism Main Notions N K TBb e W inert  bff64bc69cb9
-- statement:
--   The P2 M Formalism Main Notions N K TBb e W inert  bff64bc69cb9 construction uses the P2 M Formalism Main Notions N K TBb e W inert  bff64bc69cb9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/TrivialBoundTargetOfPsi.lean#L35-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/TrivialBoundTargetOfPsi.lean#L35-L43

import Definitions.hex_b4.hex_15.Def_Formalism_AdmissibleDesigns_URepApply
import Definitions.hex_22.hex_d2.Def_Formalism_AdmissibleDesigns_TrivialBoundGeneral
import Definitions.hex_3b.hex_d5.Def_Formalism_AdmissibleDesigns_CycMatchRec
import Definitions.hex_ee.hex_e9.Def_Formalism_AdmissibleDesigns_TrivialBoundTargetOfPsi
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
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.TBb
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Formalism.WeaklyAdmissibleFiltrations Formalism.NG Formalism.RepresentationBoundsCohomology.BR Formalism.MainNotions.N.K.TB
open Formalism.MainNotions Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N.K.ShaT
open Formalism.RepresentationBoundsCohomology.ringDataObjects (RingData RingDef)
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i)

theorem P2M_Formalism_MainNotions_N_K_TBb_eW_inert__bff64bc69cb9 {w : HeightOneSpectrum (𝓞 D.host.E)} (hw : w ∈ placesOver D.host.E (D.nd.l i))
    (h : Br.G D.nbr i w hw) (hh : h ∈ Br.inert D.nbr i w hw) :
    (eW i dc hw).symm h ∈ (Ine (F := D.host.E) (Aw i dc (idx i dc w))).subgroupOf (Dw i dc (idx i dc w)) := by sorry

alias «Formalism».«MainNotions».«N».«K».«TBb».«eW_inert'» := P2M_Formalism_MainNotions_N_K_TBb_eW_inert__bff64bc69cb9
