-- Prove2me | Theorems.hex_30.hex_47.Thm_GlobalTheory_TauLocal_isCub_of_inj
-- name    : GlobalTheory.TauLocal.isCub_of_inj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T16:16:51.368619+00:00
-- url     : https://prove2.me/theorems/304706e4-c901-535c-90e5-9285e9aa56d2
-- title:
--   Tau Local: is Cub of inj
-- statement:
--   The Tau Local construction uses the is Cub of inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTauLattice.lean#L209-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTauLattice.lean#L209-L215

import Mathlib
import Definitions.hex_92.hex_93.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUnifOfIsMumfordOf
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_1f.hex_2e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullUUnitsCompatGeneric
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_28.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTauLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TauLocal
variable {A U : Type} [CommGroup A] [CommGroup U]

theorem GlobalTheory.TauLocal.isCub_of_inj {P : Type} {V : P → Type} [∀ p, CommGroup (V p)] (F : ∀ p, U →* V p)
    (hF : ∀ u u' : U, (∀ p, F p u = F p u') → u = u') {θ : A → A → A → U}
    (h : ∀ p, IsCub (fun x y z => F p (θ x y z))) : IsCub θ := by sorry
