-- Prove2me | Theorems.hex_0f.hex_4d.Thm_GlobalTheory_LeviSign_of_atoms
-- name    : GlobalTheory.LeviSign.of_atoms
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T16:15:59.26003+00:00
-- url     : https://prove2.me/theorems/0f4d3e91-6d19-5455-8171-2fba0b5629af
-- title:
--   Levi Sign: of atoms
-- statement:
--   The Levi Sign construction uses the of atoms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LeviMonotoneInParabolic.lean#L50-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LeviMonotoneInParabolic.lean#L50-L88

import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_de.hex_56.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LabesseWaldspurger
import Definitions.hex_16.hex_94.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConstantTermVanishing
import Definitions.hex_47.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointRadical
import Definitions.hex_e0.hex_c7.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspidalNoRadicalFixed
import Definitions.hex_e8.hex_35.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_StandardMaximalParabolic
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_f5.hex_64.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeviMonotoneInParabolic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (IsTestData PPol Tor Phi PhiOK PhiReal ellKernel Gap NoFixed IsLatticeConj GeomExpansion EllipticPart TraceEq)
open GlobalTheory.PRep (IsAdmissible)
open GlobalTheory.TrMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Chamber GlobalTheory.TruncKer GlobalTheory.Cusp
noncomputable section
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.LeviSign
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (perp extSub coordR act parab)

theorem GlobalTheory.LeviSign.of_atoms {X : Type} [DecidableEq X] (S : Finset X → Prop) (h0 : S ∅)
    (hU : ∀ A B, S A → S B → S (A ∪ B)) (hD : ∀ A B, S A → S B → S (A \ B))
    (𝒢 : Finset (Finset X)) (hG : ∀ G ∈ 𝒢, S G) (T : Finset X)
    (h1 : ∀ x ∈ T, ∃ G ∈ 𝒢, x ∈ G) (h2 : ∀ x ∈ T, ∀ y, (∀ G ∈ 𝒢, (x ∈ G ↔ y ∈ G)) → y ∈ T) : S T := by sorry
