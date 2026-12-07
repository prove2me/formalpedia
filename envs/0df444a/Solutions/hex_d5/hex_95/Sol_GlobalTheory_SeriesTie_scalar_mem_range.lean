-- Prove2me | solution 1 for GlobalTheory.SeriesTie.scalar_mem_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:22:22.20101+00:00
-- url     : https://prove2.me/submissions/bacebf21-3b92-430c-908d-970b105b81d5

import Mathlib
import Definitions.hex_98.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeRealRdIff
import Definitions.hex_b2.hex_77.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyAlgHomOfIsIntegral
import Theorems.hex_d0.hex_3a.Thm_GlobalTheory_SeriesTie_Faithful_mem_range_of_smul
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_83.hex_8d.Thm_GlobalTheory_SeriesTie_realRd_apply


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
open Formalism.IndefR.Links
open Formalism.L2.Host (embLL0)
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.SeriesTie
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {Γ : Type} [Group Γ] [Fintype Γ] {Pl0 I0 T : Type}
  {A3 : FamIn3 D.what₂.LL Γ Pl0 I0 (List ℕ) T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
  {Rl : RealDat3 D A3 Ks} {cG : G0 Rl.Pg D.R.r ≃* G0g D.nd} {S : NX.RatDat D.ntw} (YS : NX.NExpRealS Rl cG S)
  (v₀ : ∀ (j : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (Rl.MW j σ).Vec)
  {ρ : Setup D.ntw} (hρ : ρ.Good) (i : D.ntw.Tw) (j : Fin D.R.m) (b : Bool)
variable {YS v₀ i j b}
namespace GlobalTheory.SeriesTie
theorem _root_.solution {ν u : ℂ} (hu : u ≠ 0) (hF : Faithful (realRd YS v₀ hρ i j b ν))
    (h1 : RatBase (realRd YS v₀ hρ i j b ν)) (h2 : RatBase (realRd YS v₀ hρ i j b (u * ν))) {s g P}
    (hd : ρ.IsDatum i j b s g P) (h0 : ρ.theta i j b g P ≠ 0) : ∃ y, ρ.e i b y = u := by
  obtain ⟨f, hf⟩ := h2 s g P hd
  refine hF.mem_range_of_smul h0 (h1 s g P hd) ⟨f, ?_⟩
  rw [← hf, realRd_apply YS v₀ hρ i j b ν, realRd_apply YS v₀ hρ i j b (u * ν), smul_smul, mul_inv, mul_inv_cancel_left₀ hu]
end GlobalTheory.SeriesTie
