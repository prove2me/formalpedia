-- Prove2me | solution 1 for GlobalTheory.TrueGeo.HtEvalUp.le_mul_finsum_cond
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T18:52:47.309646+00:00
-- url     : https://prove2.me/submissions/2c7fc75b-0102-4d65-b240-b161c74ac564

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_dc.hex_37.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValAtEqOfResidueFieldHom
import Definitions.hex_25.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SumLogEmbeddingAddFinsumLogAdicAbvEqZero
import Definitions.hex_8b.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinsumSubConst
import Definitions.hex_f8.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HtTrivAndNefIff
import Definitions.hex_1f.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicMetricGeneratedSectionsBound
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar Formalism.BasicNotions GlobalTheory.TrueGeo
open GlobalTheory GlobalTheory.TrueGeo GlobalTheory.TrueGeo.HtEvalUp
namespace GlobalTheory.TrueGeo.HtEvalUp
theorem _root_.solution {α : Type} {p : α → Prop} {d : ℕ} (hd : Nat.card {y // p y} = d) (hd0 : d ≠ 0)
    (r c : ℝ) (f g : α → ℝ) (h : ∀ y, p y → c + g y ≤ r * f y) :
    (d : ℝ) * c + ∑ᶠ (y) (_ : p y), g y ≤ r * ∑ᶠ (y) (_ : p y), f y := by
  have : Finite {y // p y} := Nat.finite_of_card_ne_zero (hd ▸ hd0)
  letI := Fintype.ofFinite {y // p y}
  rw [← finsum_subtype_eq_finsum_cond, ← finsum_subtype_eq_finsum_cond, finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype, ← hd, Nat.card_eq_fintype_card, Finset.mul_sum]
  calc (Fintype.card {y // p y} : ℝ) * c + ∑ i : {y // p y}, g i = ∑ i : {y // p y}, (c + g i) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    _ ≤ _ := Finset.sum_le_sum fun i _ => h i.1 i.2
end GlobalTheory.TrueGeo.HtEvalUp
