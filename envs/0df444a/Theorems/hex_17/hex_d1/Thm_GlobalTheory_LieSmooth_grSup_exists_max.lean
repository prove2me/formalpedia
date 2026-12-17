-- Prove2me | Theorems.hex_17.hex_d1.Thm_GlobalTheory_LieSmooth_grSup_exists_max
-- name    : GlobalTheory.LieSmooth.grSup_exists_max
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:36:39.756232+00:00
-- url     : https://prove2.me/theorems/17d194cb-dbc9-5998-955d-dbc06870e5ad
-- title:
--   Lie Smooth: gr Sup exists max
-- statement:
--   The Lie Smooth construction uses the gr Sup exists max property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GradedIdealNormSuccessiveMinimum.lean#L22-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GradedIdealNormSuccessiveMinimum.lean#L22-L49

import Mathlib
import Definitions.hex_98.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedIdealFgNeBot
import Definitions.hex_5f.hex_61.Def_Formalism_LocalToGlobal_LatticeGeometry_OperatorNormFibers_HnStepEqOfNorm
import Definitions.hex_36.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LnStepFalse
import Definitions.hex_41.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedIdealNormSuccessiveMinimum
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.Pj
open GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.Toroidal GlobalTheory.LocM.Frm GlobalTheory.HeightParts
open GlobalTheory.GradedNorm GlobalTheory.LieHt
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.LieSmooth
open GlobalTheory GlobalTheory.LieSmooth

theorem GlobalTheory.LieSmooth.grSup_exists_max {K : Type} [Field K] {C : Type} [NormedField C] [IsUltrametricDist C] (j : K →+* C)
    (I : Submodule (𝓞 K) K) (hfg : I.FG) (hne : I ≠ ⊥) :
    ∃ a ∈ I, a ≠ 0 ∧ ∀ b ∈ I, ‖j b‖ ≤ ‖j a‖ := by sorry
