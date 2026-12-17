-- Prove2me | solution 1 for GlobalTheory.TwFam.HasAdicSum.not_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:12:21.997288+00:00
-- url     : https://prove2.me/submissions/2246401c-450b-47dc-b56d-b5943e1a67ca

import Mathlib
import Definitions.hex_31.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsLeadOfUnif
import Definitions.hex_48.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalEnd
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_ed.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsToricRankOneBis

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TwFam
variable {R : Type} [CommRing R] [IsDomain R]
variable {I : Ideal R} {D : DegData R I} {A : PolAV (Sp (FractionRing R))} {G : Over (Sp R)} [GrpObj G] [IsCommMonObj G]
namespace GlobalTheory.TwFam
namespace HasAdicSum
theorem _root_.solution {I : Ideal R} {D : DegPre R} {a : D.P.A ⟶ D.P.A} {n j : ℤ} {β : D.X} {s : SecT D a n j β} {e : ℕ}
    (hs : ¬ Van I s e) (F : ∀ δ, SecT D a n j δ) : ¬ HasAdicSum I (w := fun _ : ℕ => β) (fun _ => s) F :=
  fun H => Set.infinite_univ ((H.1 e).subset fun _ _ => hs)
end HasAdicSum
end GlobalTheory.TwFam
