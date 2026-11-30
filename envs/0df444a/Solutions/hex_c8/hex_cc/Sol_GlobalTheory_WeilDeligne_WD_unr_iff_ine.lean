-- Prove2me | solution 1 for GlobalTheory.WeilDeligne.WD.unr_iff_ine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T04:06:22.490344+00:00
-- url     : https://prove2.me/submissions/464c93de-c9cd-4ca8-930e-1e5d91b08748

import Mathlib
import Definitions.hex_84.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MonodromyZeroOfWeilDeligneRepClassIff
import Definitions.hex_27.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivOfMapEq
import Theorems.hex_d1.hex_4e.Thm_GlobalTheory_WeilDeligne_WD_ind
import Theorems.hex_63.hex_13.Thm_GlobalTheory_WeilDeligne_WD_inePol_of_mem_Ine
import Theorems.hex_4c.hex_20.Thm_GlobalTheory_WeilDeligne_WD_lpDim_mk
import Theorems.hex_4e.hex_e9.Thm_GlobalTheory_WeilDeligne_WD_unr_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.unr_mk



set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial TensorProduct Module
open GlobalTheory GlobalTheory.WeilDeligne
variable {E Ω : Type*} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
variable {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
open GlobalTheory.WeilDeligne.WD
open Unram
namespace GlobalTheory.WeilDeligne.WD
theorem _root_.solution (a : WD h) :
    unr a ↔ mono0 a ∧ ∀ σ ∈ Ine (F := E) A, inePol a σ = (X - 1) ^ lpDim a := by
  induction a using ind with
  | hP n a =>
    rw [unr_mk, monodromyZero_ofWeilDeligneRepClass_iff, lpDim_mk]
    refine and_congr Iff.rfl ⟨fun h1 σ hσ => ?_, fun h1 σ => ?_⟩
    · rw [inePol_of_mem_Ine _ hσ, charPol_mk, h1, LinearMap.charpoly_one]
    · have h2 := h1 σ σ.2
      rw [inePol_of_mem_Ine _ σ.2, charPol_mk] at h2
      have h3 := LinearMap.aeval_self_charpoly (a.ρ (ineIncl h σ))
      erw [h2] at h3
      rw [map_pow, map_sub, aeval_X, map_one] at h3
      have h4 : End.IsSemisimple (a.ρ (ineIncl h σ) - algebraMap ℂ (End ℂ (Fin n → ℂ)) 1) :=
        End.isSemisimple_sub_algebraMap_iff.mpr (a.semisimple _)
      rw [map_one] at h4
      exact sub_eq_zero.mp (End.eq_zero_of_isNilpotent_isSemisimple ⟨_, h3⟩ h4)
end GlobalTheory.WeilDeligne.WD
