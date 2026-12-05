-- Prove2me | Theorems.hex_2e.hex_92.Thm_GlobalTheory_ArchRec_Lift_equiv_iff
-- name    : GlobalTheory.ArchRec.Lift.equiv_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:11:03.557586+00:00
-- url     : https://prove2.me/theorems/2e92126c-b1fb-504f-9795-5b5723a7813e
-- title:
--   Lift: equiv iff
-- statement:
--   The Lift construction uses the equiv iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaCorrespondenceModelsOfCoversRealPlace.lean#L155-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaCorrespondenceModelsOfCoversRealPlace.lean#L155-L175

import Mathlib
import Definitions.hex_e8.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_L2UnitaryRepresentationData
import Definitions.hex_cc.hex_08.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaCorrespondenceModelsOfCoversRealPlace
import Theorems.hex_fe.hex_d7.Thm_UpperTheory_MUQ_equiv_iff
import Theorems.hex_ae.hex_2f.Thm_UpperTheory_MU_equiv_iff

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

theorem GlobalTheory.ArchRec.Lift.equiv_iff (h : KTie R M τ l c b true e u) {r s n : ℕ} {A' : Mn n → (Z → ℂ) → (Z → ℂ)} {φ : Mat r s → Mn n}
    {c' : ℚ} {a' : Mat r s →ₗ[ℂ] Module.End ℂ (MvPolynomial σ ℂ)} (hs : Side A' pt κ φ c' a') {L : Set (Mn n)}
    (hL : φ '' upq r s = L) {U' : Type} (Rel : Mn n → U' → U' → Prop) (w : U' → U) (β : Mat r s → Module.End ℂ U)
    (hR : ∀ Y ∈ upq r s, ∀ x y, Rel (φ Y) x y ↔ w y = β Y (w x) + ((c' : ℂ) * Y.trace) • w x)
    {f : MvPolynomial ι ℂ → kfin M τ → U'} {B : MvPolynomial σ ℂ →ₗ[ℂ] R.HK.V →ₛₗ[starRingEnd ℂ] U}
    (hB : ∀ P v, B (κ P) (u v) = w (f P v)) :
    (∀ Y ∈ L, ∀ P P', PolDer A' pt Y P P' → ∀ v, Rel Y (f P v) (f P' v)) ↔
      ∀ Y ∈ upq r s, ∀ P v, B (a' Y P) v = β Y (B P v) := by sorry
