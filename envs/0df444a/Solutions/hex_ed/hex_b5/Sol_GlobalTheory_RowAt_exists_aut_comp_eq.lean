-- Prove2me | solution 1 for GlobalTheory.RowAt.exists_aut_comp_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:53:41.160609+00:00
-- url     : https://prove2.me/submissions/d9233dfb-8a87-4014-9e92-0af5226ce111

import Mathlib
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_d3.hex_dc.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_ImaginaryRootConj
import Definitions.hex_8f.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsFrobAllEmbeddings

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators TensorProduct
open Classical NumberField IsDedekindDomain Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.L2.Pj Formalism.L2.DIV Formalism.BasicNotions GlobalTheory.RowLaw GlobalTheory.RowAt GlobalTheory.GoodDepth
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open GlobalTheory GlobalTheory.RowAt
namespace GlobalTheory.RowAt
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] (τ₀ τ : E →+* ℂ) :
    ∃ σ : E ≃ₐ[ℚ] E, τ = τ₀.comp (σ : E →+* E) := by
  obtain ⟨σ, hσ⟩ := NumberField.ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ) τ₀ τ (Subsingleton.elim _ _)
  exact ⟨σ.symm, hσ.symm⟩
end GlobalTheory.RowAt
