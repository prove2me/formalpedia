-- Prove2me | Theorems.hex_2a.hex_92.Thm_GlobalTheory_ZH_FibreIndep_linearIndependent_pullM
-- name    : GlobalTheory.ZH.FibreIndep.linearIndependent_pullM
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T20:44:05.653991+00:00
-- url     : https://prove2.me/theorems/2a9237fa-da11-5f79-825b-2db8df5b9870
-- title:
--   Fibre Indep: linear Independent pull M
-- statement:
--   The Fibre Indep construction uses the linear Independent pull M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/LinearIndependentThetaBasisGeometricFibre.lean#L19-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/LinearIndependentThetaBasisGeometricFibre.lean#L19-L44

import Mathlib
import Definitions.hex_8d.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_KfBijective
import Definitions.hex_d8.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsInvertibleAdaptedBasisLinkMatrix
import Definitions.hex_05.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UniversalBasisMoveBaseChange
import Definitions.hex_b5.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LinearIndependentThetaBasisGeometricFibre
import Theorems.hex_94.hex_70.Thm_GlobalTheory_AbLaw_SecOn_finite
import Theorems.hex_b5.hex_71.Thm_GlobalTheory_Descent_finite
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
open GlobalTheory.UT GlobalTheory.ZH.ClassWeight
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.FibreIndep
open GlobalTheory.VVRank GlobalTheory.UnivBasisMove

theorem GlobalTheory.ZH.FibreIndep.linearIndependent_pullM (hS : SecBaseChangeAnySt) {S : Scheme.{0}} (P : PolAV S) (n : ℕ) (hn : 1 ≤ n)
    {T T' : Over S} [IsAffine T.left] [IsAffine T'.left] (p : T'.left) (hp : ∀ q, q = p) (h : T' ⟶ T)
    {J : Type} [Fintype J] (hJ : Fintype.card J = n ^ P.g) (s : J → SecM P.A P.L n T)
    (hs : ∀ x, ∃ c : J → Γ(T.left, ⊤), x = ∑ i, c i • s i) :
    LinearIndependent Γ(T'.left, ⊤) (fun i => pullM P.A P.L n h (s i)) := by sorry
