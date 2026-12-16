-- Prove2me | solution 1 for GlobalTheory.T.torsion_rank_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T16:01:13.790061+00:00
-- url     : https://prove2.me/submissions/46efc8e1-0542-45a8-9629-3e8e861e8154

import Mathlib
import Definitions.hex_68.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TorsionRankBound
import Definitions.hex_7c.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasLinForms
import Definitions.hex_d5.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TorsionRankBoundStatement
import Theorems.hex_58.hex_64.Thm_GlobalTheory_CharRankZ_finrank_int_le_min


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef GlobalTheory.Cartier
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H} {Xo : Moduli D l} {c : Coeff l} (Z : GMod Xo c) (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R] (ξ : Sp R ⟶ Z.X) (t : SAB H (Sp R)), SABMap t Z.t ξ → ∀ (P : PELUnif (maximalIdeal R) t), IsCN R → IsEtaleCompletion (Scheme.stalkClosedPointTo ξ).hom → P.TorsionIso → Module.finrank ℤ P.D.toPre.X ≤ Module.finrank ℚ E * min D.p D.q := by
  first | exact @GlobalTheory.CharRankZ.finrank_int_le_min | exact GlobalTheory.CharRankZ.finrank_int_le_min | (intros; apply GlobalTheory.CharRankZ.finrank_int_le_min <;> assumption)
end _root_.GlobalTheory.T
