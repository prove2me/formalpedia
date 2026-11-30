-- Prove2me | solution 1 for GlobalTheory.HilbGlue.bc_fst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:13:02.530969+00:00
-- url     : https://prove2.me/submissions/74bb110b-17d6-4a33-aea5-194aa01d29e9

import Mathlib
import Definitions.hex_d6.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHilbRep
import Definitions.hex_f0.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComapEqKerIff
import Definitions.hex_cf.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdealSheafDataOfCompatibleStatement
import Definitions.hex_56.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealSheafGlueOfOpenImmersionsStatement
import Definitions.hex_53.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertPointGlueOpenCover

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
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GlobalTheory.HilbertSch GlobalTheory.HilbGlue
open GlobalTheory GlobalTheory.HilbGlue
variable {S Z : Scheme.{0}} (z : Z ⟶ S)
namespace GlobalTheory.HilbGlue
theorem _root_.solution {T T' : Scheme.{0}} (c : T' ⟶ T) (g : T ⟶ S) (k : T' ⟶ S) (w : c ≫ g = k) :
    bc z c g k w ≫ pullback.fst z g = pullback.fst z k := by
  simp only [bc, pullback.map, pullback.lift_fst, Category.comp_id]
end GlobalTheory.HilbGlue
