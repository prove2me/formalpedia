-- Prove2me | solution 2 for GlobalTheory.ArchRec.Lift.isInv_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T20:47:20.824572+00:00
-- url     : https://prove2.me/submissions/d8cef32f-d2be-4907-acbe-14b9f6aa9740

import Mathlib
import Definitions.hex_e8.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_L2UnitaryRepresentationData
import Definitions.hex_cc.hex_08.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaCorrespondenceModelsOfCoversRealPlace
import Theorems.hex_8d.hex_d4.Thm_GlobalTheory_ArchRec_Lift_star_shift
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_05.hex_89.Thm_GlobalTheory_Mass_IsFinProj_surjective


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
namespace GlobalTheory.ArchRec.Lift
theorem _root_.solution (h : KTie R M τ l c b true e u) (hs : Side A pt κ (phiFr (M.fr τ) b e) c a)
    {f : MvPolynomial ι ℂ →ₗ[ℂ] kfin M τ →ₗ[ℂ] U} {B : MvPolynomial σ ℂ →ₗ[ℂ] R.HK.V →ₛₗ[starRingEnd ℂ] U}
    (hB : ∀ P v, B (κ P) (u v) = f P v) : IsInv M τ A pt f ↔ PInv a R B := by
  have key : ∀ Y ∈ upq p q, ∀ P v, B (a Y P + ((c : ℂ) * Y.trace) • P) v +
      B P (R.HK.act Y v + ((c : ℂ) * Y.trace) • v) = B (a Y P) v + B P (R.HK.act Y v) := by
    intro Y hY P v
    rw [map_add, map_add, map_smul, LinearMap.map_smulₛₗ, star_shift hY, LinearMap.add_apply, LinearMap.smul_apply,
      neg_smul]
    abel
  constructor
  · intro hi Y hY P v
    obtain ⟨P, rfl⟩ := κ.surjective P
    obtain ⟨v, rfl⟩ := h.bij.2 v
    obtain ⟨P', hP'⟩ := κ.surjective (a Y (κ P) + ((c : ℂ) * Y.trace) • κ P)
    obtain ⟨v', hv'⟩ := h.bij.2 (R.HK.act Y (u v) + ((c : ℂ) * Y.trace) • u v)
    have := hi _ (h.lie ▸ Set.mem_image_of_mem _ hY) P P' v v' ((hs.der Y hY P P').2 hP') ((h.der Y hY v v').2 hv')
    rw [← hB, ← hB, hP', hv', key Y hY] at this
    exact this
  · intro hi X hX P P' v v' hP hv
    rw [← h.lie] at hX
    obtain ⟨Y, hY, rfl⟩ := hX
    rw [← hB, ← hB, (hs.der Y hY P P').1 hP, (h.der Y hY v v').1 hv, key Y hY]
    exact hi Y hY _ _
end GlobalTheory.ArchRec.Lift
