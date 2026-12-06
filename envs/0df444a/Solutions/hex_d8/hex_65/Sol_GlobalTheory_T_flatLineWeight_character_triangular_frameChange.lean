-- Prove2me | solution 1 for GlobalTheory.T.flatLineWeight_character_triangular_frameChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:59:26.313357+00:00
-- url     : https://prove2.me/submissions/5f83b0cc-33ae-41c0-bcbd-c1c97680a50e

import Mathlib
import Definitions.hex_13.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatLineWeightCharacterTriangularFrameChange
import Mathlib
import Definitions.hex_48.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameCoord
import Definitions.hex_c5.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatLineWeightCharacterTriangularFrameChangeStatement

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Semi NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.FlatCore
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (τ : Psi H) (S : Type) [Field S] (t : Ix Dw → Sˣ), (((∏ i, t i ^ exOf Dw (flatWt Dw τ) 0 i : Sˣ)) : S) * ∏ i : Fin (Dw.mult τ.1), (t (some ⟨τ.1, i⟩) : S) = ∏ j : Fin (Dw.mult (conjEmb τ.1)), (t (some ⟨conjEmb τ.1, j⟩) : S) := by
  first | exact @GlobalTheory.FlatChar.flatWt_char | exact GlobalTheory.FlatChar.flatWt_char | (intros; apply GlobalTheory.FlatChar.flatWt_char <;> assumption)
end _root_.GlobalTheory.T
