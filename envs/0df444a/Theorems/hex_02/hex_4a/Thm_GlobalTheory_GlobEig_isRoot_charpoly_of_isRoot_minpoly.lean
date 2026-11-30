-- Prove2me | Theorems.hex_02.hex_4a.Thm_GlobalTheory_GlobEig_isRoot_charpoly_of_isRoot_minpoly
-- name    : GlobalTheory.GlobEig.isRoot_charpoly_of_isRoot_minpoly
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:47:46.176772+00:00
-- url     : https://prove2.me/theorems/024a395c-1bee-50e0-8658-57ea73544d75
-- title:
--   Glob Eig: is Root charpoly of is Root minpoly
-- statement:
--   The Glob Eig construction uses the is Root charpoly of is Root minpoly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundedEigenvaluesClasses.lean#L63-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundedEigenvaluesClasses.lean#L63-L75

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_ae.hex_a2.Def_GroundTheory_Brauer_TensorSimple
import Definitions.hex_64.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRootCharpolyOfIsRootMinpoly
import Definitions.hex_55.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedEigenvaluesClasses
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_cf.hex_58.Thm_GlobalTheory_SumScalarVanishing_isRoot_charpoly_of_isRoot_minpoly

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

theorem GlobalTheory.GlobEig.isRoot_charpoly_of_isRoot_minpoly {F C E : Type} [Field F] [Ring C] [Algebra F C]
    [FiniteDimensional F C] [Algebra.IsCentral F C] [IsSimpleRing C] [Field E] (τ : F →+* E) {n : ℕ}
    (hn : 0 < n) (ρ : C →+* Matrix (Fin n) (Fin n) E)
    (hρ : ∀ a, ρ (algebraMap F C a) = Matrix.scalar (Fin n) (τ a))
    (x : C) (μ : E) (hμ : ((minpoly F x).map τ).IsRoot μ) : (ρ x).charpoly.IsRoot μ := by sorry
