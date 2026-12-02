-- Prove2me | solution 1 for Formalism.L2.Col.vl_word_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T09:43:36.774157+00:00
-- url     : https://prove2.me/submissions/d8a37139-fb71-4db4-b35f-0e9e0ceeb3b2

import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_2f.hex_54.Def_Formalism_LocalToGlobal_Columns_LocWLemmas
import Definitions.hex_59.hex_71.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP
import Definitions.hex_69.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocGen
import Definitions.hex_a5.hex_44.Def_Formalism_LocalToGlobal_Columns_TiedValLatG
import Theorems.hex_48.hex_23.Thm_Formalism_GradedWeylDivisibility_lclosedeq_applyWord_map
import Theorems.hex_f8.hex_a4.Thm_Formalism_GradedWeylDivisibility_lclosedeq_hw_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.L2.Forms
variable {K : Type} [Field K] [NumberField K] (Pl : Rows.Places K) (pw : Pl.Pl → HeightOneSpectrum (𝓞 K))
  (hval : ∀ w (x : K), x ≠ 0 → Pl.val w x = ((vAdd (pw w) x : ℤ) : WithTop ℤ))
  {ι : Type} [Fintype ι] {n : ℕ} (s : K →+* ℂ)
namespace Formalism.L2.Col
theorem _root_.solution (lam lam' : DomWeight n) (h : lam.natW = lam'.natW) {f : MvPolynomial (Fin n × Fin n) K}
    (hf : f ∈ nbWord K lam.natW) : ∃ fZ ∈ delSq ℤ n lam', MvPolynomial.map (Int.castRingHom K) fZ = f := by
  obtain ⟨wd, rfl⟩ := hf
  refine ⟨Formalism.GradedWeylDivisibility.applyWord ℤ wd (Formalism.GradedWeylDivisibility.hw ℤ le_rfl lam'.natW), ?_, ?_⟩
  · unfold delSq Formalism.GradedWeylDivisibility.weyl
    exact Submodule.subset_span ⟨wd, rfl⟩
  · show _ = Formalism.GradedWeylDivisibility.applyWord K wd (Formalism.GradedWeylDivisibility.hw K le_rfl lam.natW)
    rw [← Formalism.GradedWeylDivisibility.lclosedeq_applyWord_map, Formalism.GradedWeylDivisibility.lclosedeq_hw_map, h]
end Formalism.L2.Col
