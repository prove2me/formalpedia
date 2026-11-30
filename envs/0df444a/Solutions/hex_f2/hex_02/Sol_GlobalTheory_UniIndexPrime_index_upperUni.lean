-- Prove2me | solution 1 for GlobalTheory.UniIndexPrime.index_upperUni
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:36:21.82043+00:00
-- url     : https://prove2.me/submissions/2b131523-b842-4823-bdf4-dea3d3c6cf8b

import Mathlib
import Definitions.hex_62.hex_ff.Def_Formalism_LocalRingCardinality_DataLevel
import Definitions.hex_5b.hex_8a.Def_Formalism_LocalRingCardinality_DataLevelD
import Definitions.hex_8f.hex_6e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GapAtLeast
import Definitions.hex_ec.hex_99.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsUnitriGlEquiv
import Theorems.hex_73.hex_77.Thm_GlobalTheory_UniIndexPrime_closure_eq
import Theorems.hex_bc.hex_2e.Thm_GlobalTheory_UniIndexPrime_mem_uniSub
import Theorems.hex_79.hex_9b.Thm_GlobalTheory_UniIndexPrime_isUnitri_glEquiv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.MainNotions.StandardLattice
open scoped TensorProduct
open GlobalTheory GlobalTheory.UniIndexPrime
namespace GlobalTheory.UniIndexPrime
theorem _root_.solution : ∀ (κ : Type) [CommRing κ] (g k : ℕ), g.Prime → Nat.card κ = g →
    (((Subgroup.closure (upperUni k κ)).index : ℕ) : ℝ) = idxColLoc g k := by
  intro κ _ g k hg hc
  haveI : Finite κ := Nat.finite_of_card_ne_zero (hc ▸ hg.ne_zero)
  letI : Fintype κ := Fintype.ofFinite κ
  have e : ZMod g ≃+* κ := ZMod.ringEquivOfPrime κ hg (by rw [← Nat.card_eq_fintype_card, hc])
  have h1 : Nat.card (GL (Fin k) (ZMod g)) = Nat.card (GL (Fin k) κ) :=
    Nat.card_congr (glEquiv k e).toEquiv
  have h2 : Nat.card {A : GL (Fin k) (ZMod g) // IsUnitri (A : Matrix (Fin k) (Fin k) (ZMod g))} =
      Nat.card (uniSub k κ) :=
    Nat.card_congr ((glEquiv k e).toEquiv.subtypeEquiv fun x =>
      (isUnitri_glEquiv k e x).trans (mem_uniSub _).symm)
  have h3 : (Nat.card (uniSub k κ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := uniSub k κ)).ne'
  rw [closure_eq, idxColLoc, idxLoc, h1, h2, eq_div_iff h3]
  exact_mod_cast (uniSub k κ).index_mul_card
end GlobalTheory.UniIndexPrime
