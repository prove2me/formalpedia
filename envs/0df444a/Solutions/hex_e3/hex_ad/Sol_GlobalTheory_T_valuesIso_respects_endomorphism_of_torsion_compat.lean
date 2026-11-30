-- Prove2me | solution 1 for GlobalTheory.T.valuesIso_respects_endomorphism_of_torsion_compat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T05:08:22.260931+00:00
-- url     : https://prove2.me/submissions/d518c2dd-54fa-431c-b26c-fb4a11cce84d

import Mathlib
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ValuesIsoRespectsEndomorphismOfTorsionCompat
import Definitions.hex_1b.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_WithISelf
import Definitions.hex_e1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ValuesIsoRespectsEndomorphismOfTorsionCompatStatement
import Theorems.hex_7f.hex_2f.Thm_GlobalTheory_Relabel_actV_compat_of_torsion


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex GlobalTheory.Relabel
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Laws → ∀ (R : Type) [CommRing R] [IsDomain R] (D D' : DegPre R) (F : Type) [Field F] [IsAlgClosed F] [Algebra (FractionRing R) F] (N N' : NumD F) (ν : NumOf D F N) (ν' : NumOf D' F N') (I : NumB.Iso N.toNumB N'.toNumB), GeoIso ν ν' I → ∀ (O : Type) [CommRing O] [StarRing O] (oa : D.P.OAct O) (oa' : D'.P.OAct O) (n : ℕ), n.Prime → (n : F) ≠ 0 → ∀ x : O, (∀ (j : ℕ) (b : N.A), b ^ n ^ j = 1 → I.φ (actV ν oa x b) = actV ν' oa' x (I.φ b)) → ∀ b, I.φ (actV ν oa x b) = actV ν' oa' x (I.φ b) := by
  first | exact @GlobalTheory.Relabel.actV_compat_of_torsion | exact GlobalTheory.Relabel.actV_compat_of_torsion | (intros; apply GlobalTheory.Relabel.actV_compat_of_torsion <;> assumption)
end _root_.GlobalTheory.T
