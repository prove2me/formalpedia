-- Prove2me | Theorems.hex_23.hex_56.Thm_GlobalTheory_T_fixed_of_forall_localSubgroup_fixed_finiteAdelic
-- name    : GlobalTheory.T.fixed_of_forall_localSubgroup_fixed_finiteAdelic
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T16:58:32.846821+00:00
-- url     : https://prove2.me/theorems/23560482-4f00-564a-a3b2-5121cb808e1a
-- title:
--   T: fixed of forall local Subgroup fixed finite Adelic
-- statement:
--   The T construction uses the fixed of forall local Subgroup fixed finite Adelic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FixedOfForallLocalSubgroupFixedFiniteAdelicStatement.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FixedOfForallLocalSubgroupFixedFiniteAdelicStatement.lean#L18-L19

import Mathlib
import Definitions.hex_8b.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FixedOfForallLocalSubgroupFixedFiniteAdelic
import Mathlib
import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_49.hex_45.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ExponentSeparation
import Definitions.hex_60.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralMulRightOfCompact
import Definitions.hex_db.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelFamOfNotMem
import Definitions.hex_ee.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FixedOfForallLocalSubgroupFixedFiniteAdelicStatement
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm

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
open scoped Classical
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.TrIdem
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.fixed_of_forall_localSubgroup_fixed_finiteAdelic : ∀ (D : D7) (V : HSp D) (W : Type) [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ (GfC V) W), GlobalTheory.PRep.IsSmooth σ → ∀ (K' : ∀ v, Subgroup (GLoc D.sp.cm.sig V.gram v)), (∀ v, K' v ≤ Kv V v) → ∀ x : W, (∀ v, ∀ k ∈ K' v, σ (locFin V v k) x = x) → ∀ g : GfC V, (∀ v, finLoc V v g ∈ K' v) → σ g x = x := by sorry
