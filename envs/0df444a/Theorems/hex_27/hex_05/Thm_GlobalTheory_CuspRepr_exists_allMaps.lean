-- Prove2me | Theorems.hex_27.hex_05.Thm_GlobalTheory_CuspRepr_exists_allMaps
-- name    : GlobalTheory.CuspRepr.exists_allMaps
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:12:07.369284+00:00
-- url     : https://prove2.me/theorems/27052e05-a2dc-5a5c-82f2-faf793390f19
-- title:
--   Cusp Repr: exists all Maps
-- statement:
--   The Cusp Repr construction uses the exists all Maps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsAllMaps.lean#L27-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsAllMaps.lean#L27-L101

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_49.hex_45.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ExponentSeparation
import Definitions.hex_30.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedHolomorphicFormEqMultiplicitySpaceValue
import Definitions.hex_de.hex_42.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicTransportMeasureThird
import Definitions.hex_19.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsL2AdelicQuotientModelEquivalenceStatement
import Definitions.hex_94.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CuspidalOfContinuousRepresentativeStatement
import Definitions.hex_ef.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsAllMaps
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
open Formalism.MainNotions.S
noncomputable section
open GlobalTheory.HolDict GlobalTheory.BackForm
open scoped Classical
open GlobalTheory GlobalTheory.CuspRepr
set_option maxHeartbeats 4000000

theorem GlobalTheory.CuspRepr.exists_allMaps : ∀ (D : D7) (θ : D.what₂.Tau → (TensorProduct D.host.F (Ainf D.host.F) D.host.E →+* ℂ)), IsInfFam θ → ∀ (V : HSp D) (S : D.what₂.Tau → SPar) (M : DSModel V S) (μ : Measure (GA D V)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant], ∀ Φ ∈ homDS M (RG V μ) (GlobalTheory.Cusp.L2cusp V μ), ∀ K : Subgroup (GfC V), IsOpen (K : Set (GfC V)) → (∀ k ∈ K, ∀ y, RG V μ (k : GA D V) (Φ y) = Φ y) → ∃ T ∈ GlobalTheory.CuspMult.allMaps θ M, ∀ v : M.Vec, lift (GQ V) (Φ fun τ => (v τ : M.H τ)) =ᵐ[μ] T v := by sorry
