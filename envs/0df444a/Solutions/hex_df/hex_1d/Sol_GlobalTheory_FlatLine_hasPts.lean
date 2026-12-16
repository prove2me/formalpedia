-- Prove2me | solution 1 for GlobalTheory.FlatLine.hasPts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T12:35:13.247438+00:00
-- url     : https://prove2.me/submissions/a17cbd3d-809c-49af-b37f-4f4b93130b35

import Mathlib
import Definitions.hex_46.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFlatSecRankZero
import Definitions.hex_d5.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameLawsOfModuli
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_1f.hex_92.Def_Formalism_LocalToGlobal_ProjectiveLattices_LocFld
import Definitions.hex_23.hex_f1.Def_Formalism_LocalToGlobal_ProjectiveLattices_LocFrLoc
import Definitions.hex_03.hex_5e.Def_Formalism_LocalToGlobal_ProjectiveLattices_GenSpecCut
import Definitions.hex_67.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNumberFieldPoint
import Theorems.hex_1c.hex_6c.Thm_GlobalTheory_FlatLine_framesOn_nonempty
import Theorems.hex_e0.hex_2a.Thm_GlobalTheory_FlatLine_valOn_nonempty
import Theorems.hex_e2.hex_12.Thm_Formalism_L2_PjFree_goodEmb_goodOf
import Theorems.hex_f3.hex_93.Thm_Formalism_L2_Pj_goodEmb_goodOf
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_24.hex_f3.Thm_GlobalTheory_Exist_frame_laws_of_moduli
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlatLine
open NumberField IsDedekindDomain AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.AllWt
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}
variable {r : ℕ} (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r)
namespace GlobalTheory.FlatLine
theorem _root_.solution (hpq : 1 ≤ Dw.p + Dw.q) (hg : ∀ p : ℕ, p.Prime → l.GoodAt p)
    (hU : ∀ σ, GoodEmb c σ → IsUnf (U σ)) (Z : Comp Xo c) : HasPts U Z := by
  obtain ⟨⟨-, -, -, -, hA, -⟩, h⟩ := GlobalTheory.Exist.frame_laws_of_moduli E H Dw l Xo c
  refine ⟨fun σ => ⟨framesOn_nonempty (hU _ (goodEmb_goodOf c σ)) Z, fun z _ hz => ?_⟩,
    valOn_nonempty ((h hpq).2.2 hg).1 Z⟩
  haveI : _root_.IsReduced (CAt (goodOf c σ)) := inferInstanceAs (_root_.IsReduced ℂ)
  exact hA _ _
end GlobalTheory.FlatLine
