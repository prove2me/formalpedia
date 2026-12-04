-- Prove2me | Theorems.hex_41.hex_33.Thm_GlobalTheory_KeyGeneric_finZ_line
-- name    : GlobalTheory.KeyGeneric.finZ_line
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T09:45:55.118241+00:00
-- url     : https://prove2.me/theorems/41337288-3278-54d1-9739-22e175276482
-- title:
--   Key Generic: fin Z line
-- statement:
--   The Key Generic construction uses the fin Z line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/KeyInvariantEqOfIndependentGenericTuples.lean#L177-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/KeyInvariantEqOfIndependentGenericTuples.lean#L177-L212

import Mathlib
import Definitions.hex_ce.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_IsSquareDeterminantComparison
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_41.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_DualNumberRingHomExt
import Definitions.hex_ee.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyPBRing
import Definitions.hex_06.hex_93.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_PwIsoIsGen
import Definitions.hex_ac.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_BasisPowerSectionsLocalBaseChange
import Definitions.hex_95.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_GenericSectionsMeetTransversally
import Definitions.hex_35.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LinearMapCompEqOnSmulOfEq
import Definitions.hex_a8.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_MemNonzeroLocusOfVia
import Definitions.hex_1e.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyInvariantAlgClosedTransversal
import Definitions.hex_b5.hex_84.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyInvariantEqOfIndependentGenericTuples
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyKa
noncomputable section
open GlobalTheory GlobalTheory.KeyGeneric

theorem GlobalTheory.KeyGeneric.finZ_line (hL : Out.Laws) {k K : Type} [Field k] [Field K] [IsAlgClosed K] [Algebra k K] {x : KeyIn k}
    {x' : KeyIn K} {φ w} {n : ℕ} {b : Fin (n ^ x.P.g) → RR x n} {b' : Fin (n ^ x.P.g) → RR x' n}
    {U : Fin x'.P.g × Fin (n ^ x.P.g) → K} {V : Fin (n ^ x.P.g) → K} {s σ : Fin x'.P.g → RR x' n} {s₁ : RR x' n}
    (hn : 4 ≤ n) (h : KeyVia x' x (algebraMap k K) φ w) (hb : IsBasis x b) (hb' : ∀ j, SecVia x' x φ w (b' j) (b j))
    (hT : AlgebraicIndependent k (Sum.elim V U)) (hs : ∀ i, Coords x' b' (fun j => U (i, j)) (s i).f)
    (hs₁ : Coords x' b' V s₁.f) (i₀ : Fin x'.P.g) (t : K) (hσ : ∀ i, i ≠ i₀ → (σ i).f = (s i).f)
    (hσ₀ : ∀ c, (show Γ(x'.P.A.left, x'.P.L.U c) from (σ i₀).f c) =
      GlobalTheory.AbLaw.cst x'.P.A.hom _ (1 - t) * (show Γ(x'.P.A.left, x'.P.L.U c) from (s i₀).f c) +
        GlobalTheory.AbLaw.cst x'.P.A.hom _ t * (show Γ(x'.P.A.left, x'.P.L.U c) from s₁.f c)) : FinZ x' σ := by sorry
