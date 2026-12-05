-- Prove2me | Theorems.hex_26.hex_48.Thm_GlobalTheory_ArchRec_Lift_pair_ext
-- name    : GlobalTheory.ArchRec.Lift.pair_ext
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:11:52.506164+00:00
-- url     : https://prove2.me/theorems/2648e243-860b-5f58-977b-2f0461f282f0
-- title:
--   Lift: pair ext
-- statement:
--   The Lift construction uses the pair ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaCorrespondenceModelsOfCoversRealPlace.lean#L147-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaCorrespondenceModelsOfCoversRealPlace.lean#L147-L153

import Mathlib
import Definitions.hex_e8.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_L2UnitaryRepresentationData
import Definitions.hex_cc.hex_08.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaCorrespondenceModelsOfCoversRealPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum
open Formalism.IndefR.Mult (DSModel dualPar parA parB)
open Formalism.MainNotions.SchurIrreducible (AdmGK ARi ARiiiUp ARiiiDown ARiiiLine DiscreteSeriesBlattner admQ5)
open GlobalTheory.IndefiniteRowSideFullHecke.ThetaSourceAction hiding Mat
open GlobalTheory.IndefiniteRowSideFullHecke.BarMatrix (SignCompat plainMat barMat)
open GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting (fockIp)
open GlobalTheory.Chain (signed)
open GlobalTheory.Chain.RealIt (LPol locS locT IsPolyIso)
open MeasureTheory Matrix
open scoped TensorProduct InnerProductSpace ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.ArchRec
noncomputable section
open GlobalTheory GlobalTheory.ArchRec GlobalTheory.ArchRec.Lift
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar} {M : DSModel V S} {τ : D.what₂.Tau} {p q : ℕ} {T : GrpData p q}
  {R : DSRep T} {l : Ix p q → ℚ} {c : ℚ} {b : Bool} {e : Ix p q ≃ Fin V.rank} {u : kfin M τ → R.HK.V}
variable {ι σ Z : Type} {A : Mn V.rank → (Z → ℂ) → (Z → ℂ)} {pt : MvPolynomial ι ℂ → (Z → ℂ)}
  (κ : MvPolynomial ι ℂ ≃ₗ[ℂ] MvPolynomial σ ℂ) {a : Mat p q →ₗ[ℂ] Module.End ℂ (MvPolynomial σ ℂ)}
  {U : Type} [AddCommGroup U] [Module ℂ U]
variable {κ}

theorem GlobalTheory.ArchRec.Lift.pair_ext (h : KTie R M τ l c b true e u)
    {B B' : MvPolynomial σ ℂ →ₗ[ℂ] R.HK.V →ₛₗ[starRingEnd ℂ] U} (H : ∀ P v, B (κ P) (u v) = B' (κ P) (u v)) :
    B = B' := by sorry
