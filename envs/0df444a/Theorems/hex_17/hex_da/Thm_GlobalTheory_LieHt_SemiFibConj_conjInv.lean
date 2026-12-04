-- Prove2me | Theorems.hex_17.hex_da.Thm_GlobalTheory_LieHt_SemiFibConj_conjInv
-- name    : GlobalTheory.LieHt.SemiFibConj.conjInv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T22:39:12.174247+00:00
-- url     : https://prove2.me/theorems/17da6cf6-62f0-5656-9f06-9f8898c7975c
-- title:
--   Semi Fib Conj: conj Inv
-- statement:
--   The Semi Fib Conj construction uses the conj Inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianFamilyConjInvariant.lean#L48-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianFamilyConjInvariant.lean#L48-L50

import Mathlib
import Definitions.hex_e9.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecJets4
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_a8.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieAlgebraMetricConjEmbeddingEqConj
import Definitions.hex_89.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFamilyConjInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory GlobalTheory.CM GlobalTheory.ArchMetricCompare GlobalTheory.LieHt
open scoped ComplexOrder
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.LieHt GlobalTheory.LieHt.SemiFibConj
open GlobalTheory.ConjUnif GlobalTheory.CM.LieMetricConj
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.LieHt.SemiFibConj.conjInv : ∀ (K : Type) [Field K] [NumberField K] (F : SemiFib K) (h : HermFam K (Fin F.P₀.g → K)),
    F.IsHerm h → GlobalTheory.Published.ConjInv h := by sorry
