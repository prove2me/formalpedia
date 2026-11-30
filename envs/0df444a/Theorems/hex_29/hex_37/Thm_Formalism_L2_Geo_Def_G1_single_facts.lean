-- Prove2me | Theorems.hex_29.hex_37.Thm_Formalism_L2_Geo_Def_G1_single_facts
-- name    : Formalism.L2.Geo.Def.G1.single_facts
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:34:08.577732+00:00
-- url     : https://prove2.me/theorems/2937da66-3472-5c99-ac78-12e9a190a16d
-- title:
--   G1: single facts
-- statement:
--   The G1 construction uses the single facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/GeometryDefinitions/SingleFacts.lean#L31-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/GeometryDefinitions/SingleFacts.lean#L31-L76

import Definitions.hex_ac.hex_00.Def_Formalism_LocalToGlobal_LatticeGeometry_GeometryDefinitions_ClsSum
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_17.hex_80.Def_Formalism_MeanHeightDescent_AverageDegreeBounds_TwistLower
import Definitions.hex_37.hex_81.Def_Formalism_LocalToGlobal_LatticeGeometry_GeometryDefinitions_SingleFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Module Matrix NumberField Formalism.BasicNotions Formalism.HN
open Formalism Formalism.L2 Formalism.L2.Geo Formalism.L2.Geo.Def Formalism.L2.Geo.Def.G1
variable {K : Type} [Field K] [NumberField K] [StarRing K] [IsTotallyComplex K]
variable {V ι : Type} [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] [Fintype ι]
  [DecidableEq ι]

theorem Formalism.L2.Geo.Def.G1.single_facts (b : Basis ι K V) (X : InfinitePlace K → Matrix ι ι ℂ) (hX : ∀ v, IsUnit (X v).det)
    (e : V) (he : e ≠ 0) :
    (∀ v, 0 < Formalism.HermitianLatticesTheory.normAt b X v e) ∧
      muDef b X (Submodule.span (𝓞 K) {e}) = -(2 / (nPl K : ℝ)) * ∑ v, Real.log (Formalism.HermitianLatticesTheory.normAt b X v e) := by sorry
