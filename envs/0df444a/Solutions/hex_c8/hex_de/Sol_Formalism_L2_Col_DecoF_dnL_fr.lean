-- Prove2me | solution 1 for Formalism.L2.Col.DecoF.dnL_fr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T02:08:53.4457+00:00
-- url     : https://prove2.me/submissions/c0dba846-7565-494c-b9f7-047855303d65

import Definitions.hex_d4.hex_29.Def_Formalism_LocalToGlobal_Columns_RecChainYUnfPol
import Definitions.hex_42.hex_e1.Def_Formalism_LocalToGlobal_Columns_DecoratedFrameDiagonalTwistDecoration
import Theorems.hex_79.hex_ae.Thm_Formalism_L2_Col_DecoF_mv_fr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Ker
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG Q : Finset (HeightOneSpectrum (𝓞 E))}
namespace Formalism.L2.Col
namespace DecoF
theorem _root_.solution (p : DecoF E n ST SG Q) (P : ST) (g : Module.Dual (𝓞 E ⧸ P.1.asIdeal) (p.deco.lk P)) (P' : Q) :
    (p.dnL P g).fr P' = p.fr P' := by
  exact DecoF.mv_fr p _ P'
end DecoF
end Formalism.L2.Col
