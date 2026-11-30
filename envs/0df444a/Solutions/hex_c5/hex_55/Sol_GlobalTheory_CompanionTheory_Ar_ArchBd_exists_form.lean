-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.ArchBd.exists_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:09:06.435147+00:00
-- url     : https://prove2.me/submissions/eb36a117-a561-46a0-8aaa-b526236c1928

import Mathlib
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_c9.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MemOfAevalEqZero
import Definitions.hex_29.hex_88.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GfForms
import Definitions.hex_75.hex_67.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArchimedeanValueBound
import Theorems.hex_30.hex_e8.Thm_GlobalTheory_CompanionTheory_Ar_ArchBd_prod_pow_single
import Theorems.hex_c9.hex_52.Thm_GlobalTheory_CompanionTheory_Ar_Flat_UnitChart_homog_C
import Theorems.hex_ce.hex_e7.Thm_GlobalTheory_CompanionTheory_Ar_Flat_UnitChart_homog_X
import Theorems.hex_cc.hex_9a.Thm_GlobalTheory_CompanionTheory_Ar_Flat_UnitChart_homog_add
import Theorems.hex_91.hex_b4.Thm_GlobalTheory_CompanionTheory_Ar_Flat_UnitChart_homog_mul
import Theorems.hex_a5.hex_7a.Thm_PositivityTheory_HtPt_Gf_aeval_mon
import Theorems.hex_4b.hex_1b.Thm_PositivityTheory_HtPt_Gf_hom_mon


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.ArchBd
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Ht
open GlobalTheory.CompanionTheory.Ar.Flat.UnitChart
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GlobalTheory.CompanionTheory.Ar.ArchBd
theorem _root_.solution {F₁ F₂ : Type} [Field F₁] [Field F₂] (y₁ : (Σ k, ι k) → F₁) (y₂ : (Σ k, ι k) → F₂)
    (c : ∀ k, ι k) (h₁ : ∀ k, y₁ ⟨k, c k⟩ ≠ 0) (h₂ : ∀ k, y₂ ⟨k, c k⟩ ≠ 0) (f : MRing ι) :
    ∃ (d : K → ℕ) (G : MRing ι), IsMultiHomog G d ∧
      aeval y₁ G = aeval (chartVec y₁ c) f * ∏ k, y₁ ⟨k, c k⟩ ^ d k ∧
      aeval y₂ G = aeval (chartVec y₂ c) f * ∏ k, y₂ ⟨k, c k⟩ ^ d k := by
  classical
  induction f using MvPolynomial.induction_on with
  | C n => exact ⟨0, C n, homog_C n, by simp, by simp⟩
  | add f g hf hg =>
    obtain ⟨df, Gf, hGf, a₁, a₂⟩ := hf
    obtain ⟨dg, Gg, hGg, b₁, b₂⟩ := hg
    refine ⟨df + dg, Gf * PositivityTheory.HtPt.Gf.mon c dg + Gg * PositivityTheory.HtPt.Gf.mon c df,
      homog_add (homog_mul hGf (PositivityTheory.HtPt.Gf.hom_mon c dg))
        (by rw [add_comm df dg]; exact homog_mul hGg (PositivityTheory.HtPt.Gf.hom_mon c df)), ?_, ?_⟩
    · simp only [map_add, map_mul, PositivityTheory.HtPt.Gf.aeval_mon, a₁, b₁, Pi.add_apply, pow_add,
        Finset.prod_mul_distrib]
      ring
    · simp only [map_add, map_mul, PositivityTheory.HtPt.Gf.aeval_mon, a₂, b₂, Pi.add_apply, pow_add,
        Finset.prod_mul_distrib]
      ring
  | mul_X f p hf =>
    obtain ⟨df, Gf, hGf, a₁, a₂⟩ := hf
    refine ⟨df + Pi.single p.1 1, Gf * X p, homog_mul hGf (homog_X p), ?_, ?_⟩
    · simp only [map_mul, aeval_X, a₁, Pi.add_apply, pow_add, Finset.prod_mul_distrib, prod_pow_single,
        chartVec]
      field_simp [h₁ p.1]
    · simp only [map_mul, aeval_X, a₂, Pi.add_apply, pow_add, Finset.prod_mul_distrib, prod_pow_single,
        chartVec]
      field_simp [h₂ p.1]
end GlobalTheory.CompanionTheory.Ar.ArchBd
