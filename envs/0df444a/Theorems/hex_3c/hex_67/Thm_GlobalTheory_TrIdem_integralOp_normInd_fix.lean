-- Prove2me | Theorems.hex_3c.hex_67.Thm_GlobalTheory_TrIdem_integralOp_normInd_fix
-- name    : GlobalTheory.TrIdem.integralOp_normInd_fix
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T16:25:35.443806+00:00
-- url     : https://prove2.me/theorems/3c673db8-d75d-5e12-bb20-79164bb088fa
-- title:
--   Tr Idem: integral Op norm Ind fix
-- statement:
--   The Tr Idem construction uses the integral Op norm Ind fix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IntegratedOperatorNormalizedIndicatorProdFixed.lean#L20-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IntegratedOperatorNormalizedIndicatorProdFixed.lean#L20-L61

import Mathlib
import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_49.hex_45.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ExponentSeparation
import Definitions.hex_60.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralMulRightOfCompact
import Definitions.hex_db.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelFamOfNotMem
import Definitions.hex_84.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegratedOperatorNormalizedIndicatorProdFixed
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
noncomputable section
open GlobalTheory GlobalTheory.TrIdem

theorem GlobalTheory.TrIdem.integralOp_normInd_fix : ∀ (D : D7) (V : HSp D) (μf : ∀ v, Measure (GLoc D.sp.cm.sig V.gram v)), (∀ v, (μf v).IsHaarMeasure) → (∀ᶠ v in cofinite, μf v (Kv V v) = 1) → ∀ ν, IsFinMeas V μf ν → ∀ (K' : ∀ v, Subgroup (GLoc D.sp.cm.sig V.gram v)), (∀ v, IsOpen (K' v : Set (GLoc D.sp.cm.sig V.gram v))) → (∀ v, K' v ≤ Kv V v) → (∀ᶠ v in cofinite, K' v = Kv V v) → ∀ (W : Type) [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ (GfC V) W) (x : W), (∀ g : GfC V, (∀ v, finLoc V v g ∈ K' v) → σ g x = x) → ∀ P, GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets.IsIntegralOp ν σ (finFn V (fun v => normInd (μf v) (K' v : Set (GLoc D.sp.cm.sig V.gram v)))) P → P x = x := by sorry
