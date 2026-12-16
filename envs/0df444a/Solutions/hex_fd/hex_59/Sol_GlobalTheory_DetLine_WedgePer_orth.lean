-- Prove2me | solution 1 for GlobalTheory.DetLine.WedgePer.orth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T21:34:27.526906+00:00
-- url     : https://prove2.me/submissions/9913ef78-55e0-46ba-81c8-d86b8310be8e

import Mathlib
import Definitions.hex_ef.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSectionOfChg
import Definitions.hex_78.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHomologyWedgeCoordinateNonzero
import Definitions.hex_99.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodLinearAlgebraHodgeSequenceExact
import Definitions.hex_e6.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PerValMulWedgeCoord
import Theorems.hex_3e.hex_60.Thm_GlobalTheory_DetLine_WedgePer_relab_inj
import Theorems.hex_b1.hex_98.Thm_GlobalTheory_DetLine_WedgePer_span_coord
import Theorems.hex_bb.hex_b1.Thm_GlobalTheory_DetLine_WedgePer_im_form
import Theorems.hex_5e.hex_fe.Thm_Formalism_L2_Pj_LieAlg_herm
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_2f.hex_53.Thm_GlobalTheory_LiftsToDetOne_block
import Theorems.hex_a7.hex_c6.Thm_GlobalTheory_ShFam_HodgeSeq_block
import Theorems.hex_2a.hex_bf.Thm_GlobalTheory_ThetaComplement_im_form
import Theorems.hex_f3.hex_c9.Thm_GlobalTheory_ZH_FibTorus_block


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.HermitianCompactForm GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor GlobalTheory.DetLine
open scoped Matrix
open GlobalTheory GlobalTheory.DetLine GlobalTheory.DetLine.WedgePer
open GlobalTheory.DetLine.WedgeCoord GlobalTheory.ShFam.HodgeSeq
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Geo.Tor.Host E} {D : Datum H} {l : Level H}
  {c : Coeff l} {e : c.F →+* ℂ} {τ : E →+* ℂ} {Di : Datum H} {x : Hor.Idx D τ → Di.La}
  {hm : Matrix (Hor.Idx D τ) (Hor.Idx D τ) E} {g : ℕ} {Hm : Matrix (Fin g) (Fin g) ℂ} {P : Di.La →+ (Fin g → ℂ)}
  {W : Pad.Letter D → Fin g → ℂ} {Q : Di.La →+ (Pad.Letter D → ℂ)}
namespace GlobalTheory.DetLine.WedgePer
theorem _root_.solution (h : PerData c e Di Hm P W Q) {z w : Pad.Letter D} (hzw : z.1 ≠ w.1) : herm Hm (W z) (W w) = 0 :=
  block Di (fun z => Formalism.L2.PjFree.relab c e z.1) Q (fun z w => herm Hm (W z) (W w)) h.2.2.2.2.2.2 (span_coord h)
    (im_form h) (fun h' => hzw (relab_inj c e h'))
end GlobalTheory.DetLine.WedgePer
