-- Prove2me | solution 1 for GlobalTheory.T.level_change_locally_finite_type
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T04:08:23.125709+00:00
-- url     : https://prove2.me/submissions/c324be1e-d0b6-49f8-8774-4fa896b4df78

import Mathlib
import Definitions.hex_17.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelChangeLocallyFiniteType
import Mathlib
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapPairDetCovec
import Definitions.hex_07.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelChangeLocallyFiniteTypeStatement
import Theorems.hex_fb.hex_ea.Thm_GlobalTheory_FlatModel_locallyOfFiniteType_of_overIncl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.CompHt GlobalTheory.AllWt
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H} {l l' : Level H} {Xo : Moduli Dw l} {Xo' : Moduli Dw l'} {c : Coeff l} {c' : Coeff l'} (r : Xo'.XF c' ⟶ Xo.XF c) (hle : c.F ≤ c'.F), GlobalTheory.FlatModel.OverIncl r hle → LocallyOfFiniteType r := by
  first | exact @GlobalTheory.FlatModel.locallyOfFiniteType_of_overIncl | exact GlobalTheory.FlatModel.locallyOfFiniteType_of_overIncl | (intros; apply GlobalTheory.FlatModel.locallyOfFiniteType_of_overIncl <;> assumption)
end _root_.GlobalTheory.T
