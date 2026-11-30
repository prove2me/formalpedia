-- Prove2me | Theorems.hex_16.hex_8a.Thm_GlobalTheory_GlobEig_isRoot_minpoly_of_isRoot_charpoly
-- name    : GlobalTheory.GlobEig.isRoot_minpoly_of_isRoot_charpoly
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:47:44.658137+00:00
-- url     : https://prove2.me/theorems/168ab5dd-d5e0-5ec3-999a-ff4c44f31519
-- title:
--   Glob Eig: is Root minpoly of is Root charpoly
-- statement:
--   The Glob Eig construction uses the is Root minpoly of is Root charpoly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundedEigenvaluesClasses.lean#L53-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundedEigenvaluesClasses.lean#L53-L61

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_ae.hex_a2.Def_GroundTheory_Brauer_TensorSimple
import Definitions.hex_64.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRootCharpolyOfIsRootMinpoly
import Definitions.hex_55.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedEigenvaluesClasses
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount Polynomial
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.GlobEig

theorem GlobalTheory.GlobEig.isRoot_minpoly_of_isRoot_charpoly {k A E : Type} [Field k] [Ring A] [Algebra k A]
    [FiniteDimensional k A] [Field E] [Algebra k E] (y : A) (μ : E)
    (h : ((LinearMap.mulLeft k y).charpoly.map (algebraMap k E)).IsRoot μ) :
    ((minpoly k y).map (algebraMap k E)).IsRoot μ := by sorry
