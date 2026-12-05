-- Prove2me | solution 1 for GlobalTheory.SeriesTie.delU_off
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:08:30.971096+00:00
-- url     : https://prove2.me/submissions/0cbb2e74-dc96-4622-b0cd-26e2f909fd1c

import Mathlib
import Definitions.hex_2c.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FiniteDimensionalSpan
import Definitions.hex_c1.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnivCharWithUnivChar
import Definitions.hex_cc.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmQAdmissibleConjugatePairPlaces
import Theorems.hex_11.hex_1a.Thm_GlobalTheory_GalChar_delU_apply
import Theorems.hex_58.hex_4d.Thm_GlobalTheory_GalChar_isConjPl_symm
import Theorems.hex_d2.hex_11.Thm_GlobalTheory_GalChar_pair_eq
import Theorems.hex_cc.hex_30.Thm_GlobalTheory_TwistDet_exists_isConjPl
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false


section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum
  IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries
open Formalism.IndefR.Links (PolF Vc Wc)
open Neutral.B1 (Ideles)
open GlobalTheory.HeckeGal (Gab toAb IsGlobalArtin)
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
namespace GlobalTheory.SeriesTie
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
section Univ
variable {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
open Classical
private theorem portHelperc7f039c555dd {i : X.Tw} {Q : Finset (Pl D.host.E)} {M : ℕ} {P : Pl D.host.E} : P ∈ admissibleConjugatePairPlaces X i Q M ↔
    P ∈ Q ∧ ∃ P' ∈ Q, IsConjPl D.host P P' ∧ Formalism.MainNotions.NAdm.AdmQ X i {P, P'} M := Finset.mem_filter
end Univ
end GlobalTheory.SeriesTie
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum
  IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries
open Formalism.IndefR.Links (PolF Vc Wc)
open Neutral.B1 (Ideles)
open GlobalTheory.HeckeGal (Gab toAb IsGlobalArtin)
open Formalism.MainNotions.IntegralHeckeForms (TwOK ClsQ HkIdx)
open Formalism.MainNotions.NAdm (TWSet AdmQ)
open GlobalTheory.UnivChar (IsUnivChar withUnivChar)
open Formalism.L2.Host (embLL0)
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.SeriesTie
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
variable {Y : NExp D.R D.host D.what₂ D.LL0 N X} (hY : IsUnivChar Y) {i : X.Tw} {Q : Finset (Pl D.host.E)} {M : ℕ}
include hY

theorem solution (hQ : TWSet X i Q) (σ : G D.host.E N.Om) (v : ↥Q) (hv : v.1 ∉ admissibleConjugatePairPlaces X i Q M) :
    Multiplicative.toAdd (Y.delU i Q M σ) v = 0 := by
  classical
  rw [hY, GalChar.delU_apply, GalChar.delCoord]
  split_ifs with h
  · rw [GalChar.delOf, dif_neg]
    · rfl
    rintro ⟨d, h1, h2, h3, h4, h5⟩
    obtain ⟨P', hc⟩ := GlobalTheory.TwistDet.exists_isConjPl v.1
    have hP' : P' ∈ Q := h (Or.inr hc)
    have key : ∀ P, GalChar.pair D.host P = GalChar.pair D.host v.1 →
        ∃ χ : G D.host.E N.Om →* Multiplicative (ZMod (X.l i ^ M)), IsOpen (χ.ker : Set (G D.host.E N.Om)) ∧ AntiHom X.cc χ ∧
        (∀ w ∈ placesOver D.host.E (X.l i), ∀ A : ValuationSubring N.Om, IsPlaceOver A w →
          ∀ σ ∈ Dec (F := D.host.E) A, χ σ = 1) ∧
        (∀ w : PlE D.host, w ≠ P → ¬ IsConjPl D.host P w → ∀ A : ValuationSubring N.Om, IsPlaceOver A w →
          ∀ σ ∈ Ine (F := D.host.E) A, χ σ = 1) ∧
        ∀ A : ValuationSubring N.Om, IsPlaceOver A P →
          Function.Surjective fun σ : Ine (F := D.host.E) A => Multiplicative.toAdd (χ σ) := fun P e =>
      ⟨d, h1, h2, h3, fun w a c => h4 w (e ▸ fun t => t.elim a c), fun A hA x => by
        obtain ⟨σ, hσ, hx⟩ := h5 P (e ▸ Or.inl rfl) A hA (Multiplicative.ofAdd x)
        exact ⟨⟨σ, hσ⟩, congrArg Multiplicative.toAdd hx⟩⟩
    refine hv (GlobalTheory.SeriesTie.portHelperc7f039c555dd.2 ⟨v.2, P', hP', hc, fun w hw => ?_, fun w hw => ?_⟩)
    · rcases Finset.mem_insert.1 hw with rfl | hw
      · exact hQ _ v.2
      · exact Finset.mem_singleton.1 hw ▸ hQ _ hP'
    · rcases Finset.mem_insert.1 hw with rfl | hw
      · exact ⟨⟨P', by simp, hc⟩, key _ rfl⟩
      · obtain rfl := Finset.mem_singleton.1 hw
        exact ⟨⟨v.1, by simp, GalChar.isConjPl_symm hc⟩, key _ (GalChar.pair_eq hc)⟩
  · rfl
