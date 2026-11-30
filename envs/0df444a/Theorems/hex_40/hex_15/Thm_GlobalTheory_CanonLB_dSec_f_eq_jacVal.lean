-- Prove2me | Theorems.hex_40.hex_15.Thm_GlobalTheory_CanonLB_dSec_f_eq_jacVal
-- name    : GlobalTheory.CanonLB.dSec_f_eq_jacVal
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:48:23.781604+00:00
-- url     : https://prove2.me/theorems/4015ddb7-4343-4cc8-a654-8221acc93189
-- title:
--   Canon LB: d Sec f eq jac Val
-- statement:
--   The Canon LB construction uses the d Sec f eq jac Val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsUnitMkOfFormallyUnramified.lean#L716-L725
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsUnitMkOfFormallyUnramified.lean#L716-L725

import Mathlib
import Definitions.hex_3e.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FlatBCSec
import Definitions.hex_d7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_BijectiveSmulChartSec
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_6e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TangentBijectionOfValues
import Definitions.hex_02.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsAlgHomOfIsBaseChange
import Definitions.hex_ae.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitMkOfFormallyUnramified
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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory
open TopForm LB CechPic TangentOrigin
variable {k : Type} [CommRing k] {Y : Scheme.{0}}
open GlobalTheory.CanonLB
variable {p : Y ⟶ Sp k} {D : ℕ} [SmoothOfRelativeDimension D p] (K K' : CanonLB p D) {L : LB Y}
  {V W : Y.Opens}
variable {F : Type} [CommRing F]

theorem GlobalTheory.CanonLB.dSec_f_eq_jacVal (s : Fin D → LB.Sec L) (y : Sp F ⟶ Y) (hs : ∀ a, VanishesAlong (s a) y)
    (c : ((K.adj L D).pull y).ι) (hc : ⊤ ≤ ((K.adj L D).pull y).U c)
    (hi : ⊤ ≤ y ⁻¹ᵁ K.bundle.U (c PUnit.unit).1)
    (hj : ⊤ ≤ y ⁻¹ᵁ L.U ((c PUnit.unit).2 PUnit.unit)) :
    (Scheme.ΓSpecIso (CommRingCat.of F)).hom.hom (resG _ hc ((K.dSec s y hs).f c)) =
      K.jacVal s y _ _ hi hj := by sorry
