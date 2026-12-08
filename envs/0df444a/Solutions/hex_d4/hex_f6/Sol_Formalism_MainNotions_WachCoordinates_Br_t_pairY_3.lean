-- Prove2me | solution 3 for Formalism.MainNotions.WachCoordinates.Br.t_pairY
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T20:42:05.410313+00:00
-- url     : https://prove2.me/submissions/b3aba404-06c3-49ba-a2f9-b067d124b8cf

import Definitions.hex_89.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondComparisonInCoordinates
import Definitions.hex_a2.hex_cc.Def_Formalism_SharpRestriction_LevelLetterCocycles_RealExtOfExact
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} {W : LocWach PD LL O v n}
    {I : BaseId W} {T Y : LocLat G Qp LL O}
variable {e : W.DD W.one} {ι : LatHom T.L Y.L} {π : LatHom Y.L W.one.L} {E : W.DD Y}
variable [NeZero n]
theorem solution (hB : UnitBasis W e) (X : ExtIn e ι π E) (C : Coord W I T) (C₀ : Coord W I W.one)
    (i : ZMod n) (a : C.V) (b : C₀.V) :
    (coordY hB X C C₀).t i (pairY hB X C C₀ a b) = W.map ι (C.t i a) + sec hB E (C₀.t i b) := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold coordY; try unfold pairY; try unfold W.map; first | rfl | ring | abel | norm_num | simp_all | grind)
