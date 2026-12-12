-- Prove2me | solution 1 for Formalism.MainNotions.NormalSetCounting.lam_prod_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T10:44:26.133437+00:00
-- url     : https://prove2.me/submissions/f3511cfa-9968-42f7-b109-cd44c38f4188

import Definitions.hex_6b.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_PolynomialLevels_TlNonempty
import Definitions.hex_35.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PreChainLe
import Definitions.hex_70.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembDd
import Definitions.hex_48.hex_02.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MemSupportSumMonomial
import Definitions.hex_55.hex_9d.Def_Formalism_SharpRestriction_GrowthBounds_PolynomialLevels_LowestWeightNonposOffSet
import Theorems.hex_e3.hex_58.Thm_Formalism_MainNotions_NormalSetCounting_lowest_weight_nonpos_off_set
import Theorems.hex_d7.hex_cc.Thm_Formalism_MainNotions_NormalSetCounting_segZ_natCast
import Theorems.hex_a1.hex_35.Thm_Formalism_MainNotions_NormalSetCounting_Rn_vars
import Theorems.hex_9a.hex_1c.Thm_Formalism_MainNotions_NormalSetCounting_lam_Rn_le
import Theorems.hex_25.hex_7d.Thm_Formalism_MainNotions_G_GLWeightTheory_flt_lam1S_mul_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.NormalSetCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.Proposition5Numerics Formalism.MainNotions.PairMembershipBlocks
variable {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {n' r : ℕ} [NeZero n'] [NeZero r]
  {Fr : Frames n' r} {L₁ N₁ : ℕ} {J : ℕ} [NeZero J] (Dt : SignedChainData p O r J) {K : ℕ} [NeZero K]
namespace Formalism.MainNotions.NormalSetCounting
theorem _root_.solution (hV : Fr.Valid L₁ N₁) (hJ : J = Fr.J) (hnL : ∀ j, Dt.nL j = (Fr.LLset (segZ j)).card)
    (hsgn : ∀ j l, Dt.sgn j l = decide (Even (llPos Fr (segZ j) l.val)))
    (G : ℤ → MvPolynomial (ℤ × Fin K) O)
    (hG : ∀ i : ℕ, i < Fr.J → G i ∈ supported O {v : ℤ × Fin K | v.1 ∈ Fr.letters i ∧ ¬ Fr.IsW i v.1})
    (j : ZMod J) (S : Set (TL J Dt.nL r)) (Sz : Set ℤ) (hSj : ∀ t ∈ S, t.1 = j)
    (hS : ∀ s, (⟨j, s⟩ : TL J Dt.nL r) ∈ S ↔ posTL Fr (⟨j, s⟩ : TL J Dt.nL r) ∈ Sz) :
    lam1S Dt.trueLet S (∏ i ∈ Finset.range Fr.J, Rn Fr Dt.nL (G i)) ≤ lam1S LZ Sz (G (segZ j)) := by
  have hjlt : j.val < Fr.J := hJ ▸ ZMod.val_lt j
  have hmemr : j.val ∈ Finset.range Fr.J := Finset.mem_range.mpr hjlt
  rw [← Finset.mul_prod_erase _ _ hmemr]
  have h1 : lam1S Dt.trueLet S (Rn Fr Dt.nL (G (j.val : ℤ))) ≤ lam1S LZ Sz (G (segZ j)) :=
    lam_Rn_le Dt hV hnL hsgn j (G (j.val : ℤ)) (hG j.val hjlt) S Sz hS
  have h2 : lam1S Dt.trueLet S (∏ i ∈ (Finset.range Fr.J).erase j.val, Rn Fr Dt.nL (G (i : ℤ))) ≤ 0 := by
    apply lowest_weight_nonpos_off_set
    intro v hv hvS
    obtain ⟨i, hi, hvi⟩ := Finset.mem_biUnion.mp (vars_prod _ hv)
    obtain ⟨hne, hir⟩ := Finset.mem_erase.mp hi
    have hiJ : i < J := hJ ▸ Finset.mem_range.mp hir
    have hGi : G (i : ℤ) ∈ supported O {v : ℤ × Fin K | v.1 ∈ Fr.letters (segZ ((i : ℕ) : ZMod J)) ∧
        ¬ Fr.IsW (segZ ((i : ℕ) : ZMod J)) v.1} := by
      rw [segZ_natCast i hiJ]
      exact hG i (Finset.mem_range.mp hir)
    have hv1 := Rn_vars Dt hV hnL ((i : ℕ) : ZMod J) (G (i : ℤ)) hGi v hvi
    have hv2 := hSj v.1 hvS
    apply hne
    rw [← hv2, hv1, ZMod.val_natCast_of_lt hiJ]
  calc lam1S Dt.trueLet S (Rn Fr Dt.nL (G (j.val : ℤ)) * ∏ i ∈ (Finset.range Fr.J).erase j.val, Rn Fr Dt.nL (G (i : ℤ)))
      ≤ lam1S Dt.trueLet S (Rn Fr Dt.nL (G (j.val : ℤ))) + lam1S Dt.trueLet S (∏ i ∈ (Finset.range Fr.J).erase j.val, Rn Fr Dt.nL (G (i : ℤ))) :=
        GLWeightTheory.flt_lam1S_mul_le _ _ _ _
    _ ≤ lam1S LZ Sz (G (segZ j)) + 0 := add_le_add h1 h2
    _ = lam1S LZ Sz (G (segZ j)) := add_zero _
end Formalism.MainNotions.NormalSetCounting
