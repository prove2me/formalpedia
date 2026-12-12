-- Prove2me | Theorems.hex_35.hex_84.Thm_GlobalTheory_CechInv_transPair_in
-- name    : GlobalTheory.CechInv.transPair_in
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T06:07:37.374461+00:00
-- url     : https://prove2.me/theorems/358415a0-0553-5c87-9519-baa96ef3f261
-- title:
--   Cech Inv: trans Pair in
-- statement:
--   The Cech Inv construction uses the trans Pair in property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DerivativeCechCocycleInvariantVectorFieldIsCobou.lean#L121-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DerivativeCechCocycleInvariantVectorFieldIsCobou.lean#L121-L135

import Mathlib
import Definitions.hex_75.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualMapCompDualMap
import Definitions.hex_91.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsAffineOpenInfOfIsSeparated
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_c5.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivativeCechCocycleInvariantVectorFieldIsCobou
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CechKS
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CechInv
variable {K : Type} [Field K] {A : Over (Sp K)} [GrpObj A] {J : Type}

theorem GlobalTheory.CechInv.transPair_in (V : J → A.left.Opens) (P : GPt A) {v : epsR K ⟶ A} (hv : IsTangent v) {a c : J}
    (ha : P.In (V a)) (hc : ⊤ ≤ v.left ⁻¹ᵁ V c) : ⊤ ≤ transPair P v ⁻¹ᵁ pairOpen V (a, a, c) := by sorry
