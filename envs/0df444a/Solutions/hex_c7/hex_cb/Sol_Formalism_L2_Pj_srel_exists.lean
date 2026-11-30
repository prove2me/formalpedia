-- Prove2me | solution 1 for Formalism.L2.Pj.srel_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:01:20.798255+00:00
-- url     : https://prove2.me/submissions/ac12f6e7-eed3-4afc-b87b-7447aa3aef3d

import Definitions.hex_07.hex_c4.Def_Formalism_LocalToGlobal_ProjectiveLattices_GenSpecSep
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_62.hex_e8.Def_Formalism_LocalToGlobal_ProjectiveLattices_GenSpecDesc
import Theorems.hex_55.hex_5b.Thm_Formalism_L2_Pj_pmOf_snd
import Theorems.hex_b5.hex_e2.Thm_Formalism_L2_Pj_pmOf_fst
import Theorems.hex_10.hex_fd.Thm_Formalism_L2_Pj_srel_iff
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
namespace Formalism.L2.Pj
theorem _root_.solution {S : Type} [CommRing S] [Algebra c.F S] (y y' : FrPt Xo c S) (hx : y'.x = y.x) :
    ∃ a : S, SRel a y y' := by
  obtain ⟨a, ha, -⟩ := y.gen (hx ▸ y'.s)
  exact ⟨a, pmOfGS hx, pmOf_snd hx, pmOf_fst hx, (srel_iff hx y.s y'.s _ (pmOf_snd hx) (pmOf_fst hx) a).2 ha⟩
end Formalism.L2.Pj
