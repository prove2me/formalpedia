-- Prove2me | Theorems.hex_29.hex_7a.Thm_GlobalTheory_ShortUnits_vLa_betaH
-- name    : GlobalTheory.ShortUnits.vLa_betaH
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T10:55:12.982906+00:00
-- url     : https://prove2.me/theorems/297ab83f-ac69-5bab-9c68-d7348d35c6d5
-- title:
--   Short Units: v La beta H
-- statement:
--   The Short Units construction uses the v La beta H property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/NotMemOfCoprime.lean#L64-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/NotMemOfCoprime.lean#L64-L71

import Mathlib
import Definitions.hex_e4.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_ShortValDesc
import Definitions.hex_3d.hex_59.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_ShortPlaceB
import Definitions.hex_1c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_NumericalConsequencesOfPins
import Definitions.hex_44.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_EqZeroOfComplex
import Definitions.hex_f2.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_CardFunLevQ
import Definitions.hex_01.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_LatticeTrivialAtPrimeIndicesAndUnits
import Definitions.hex_9a.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IsIntegralZpowOfPowEqOne
import Definitions.hex_8b.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_NotMemOfCoprime
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ShortUnits
open GlobalTheory.LatticeIndex GlobalTheory.TrivLattice

theorem GlobalTheory.ShortUnits.vLa_betaH {D : D7} (T : Full D) (hF : LawsFull T) (j : ℕ) (hj : InR D j) {n : ℕ} (Λ : GenLat D.host.E n)
    (la : HeightOneSpectrum (𝓞 T.Q.c.F)) (hU : Λ.Unimod) (hT : Λ.TrivAt (badN D)) (hA : PullbackSections.AdaptAt Λ la) :
    vLa la (betaH (Dw := T.Q.Dw j) T.Q.c Λ) = 0 := by sorry
