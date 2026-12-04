-- Prove2me | solution 1 for GlobalTheory.FunObj.sum_reps_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T15:29:33.369761+00:00
-- url     : https://prove2.me/submissions/8614c203-3607-4d8c-beb3-86d5dd28afd5

import Mathlib
import Definitions.hex_5f.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSBArgs
import Definitions.hex_92.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridMovedTensorBoundedSupportLocallyConstantStatement
import Definitions.hex_64.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatTensorDependsBelowAndSmallTranslationInvariaStatement
import Definitions.hex_e0.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatTensorSupportBoundedByUniformizerPowStatement
import Definitions.hex_d9.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatTensorVanishesUnlessLastRowBoundedStatement
import Definitions.hex_de.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinsetCosetRepsBoundedHalfPointsStatement
import Definitions.hex_ef.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorSmallCosetHalfIsSchwartzBruhatStatement
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumOKEx
import Theorems.hex_32.hex_ac.Thm_GlobalTheory_EX_Scales_mem_univ
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MeasureTheory ValuativeRel
open scoped TensorProduct nonZeroDivisors
open GlobalTheory GlobalTheory.FunObj
open GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {A : ι → Type} [∀ j, AddCommGroup (A j)]
  {B : κ → Type} [∀ i, AddCommGroup (B i)]
open Classical
namespace GlobalTheory.FunObj
theorem _root_.solution (SA : ∀ j, A j → Prop) (SB : ∀ i, B i → Prop) (BA : ∀ j, A j → Prop) (BB : ∀ i, B i → Prop)
    (hSA : ∀ j a b, SA j a → SA j b → SA j (a - b)) (hSB : ∀ i a b, SB i a → SB i b → SB i (a - b))
    (R : ∀ j, Finset (A j)) (R' : ∀ i, Finset (B i))
    (hR2 : ∀ j x, BA j x → ∃ r ∈ R j, SA j (x - r)) (hR2' : ∀ i y, BB i y → ∃ r ∈ R' i, SB i (y - r))
    (hR3 : ∀ j, ∀ r ∈ R j, ∀ r' ∈ R j, SA j (r - r') → r = r') (hR3' : ∀ i, ∀ r ∈ R' i, ∀ r' ∈ R' i, SB i (r - r') → r = r')
    (F : (∀ j, A j) → (∀ i, B i) → ℂ)
    (hper : ∀ x y a b, (∀ j, SA j (a j)) → (∀ i, SB i (b i)) → F (x + a) (y + b) = F x y) (x : ∀ j, A j) (y : ∀ i, B i)
    (hsupp : F x y ≠ 0 → (∀ j, BA j (x j)) ∧ ∀ i, BB i (y i)) :
    ∑ q : (∀ j, R j) × (∀ i, R' i), F (fun j => (q.1 j).1) (fun i => (q.2 i).1) *
      (∏ j, if SA j (x j - (q.1 j).1) then (1 : ℂ) else 0) * (∏ i, if SB i (y i - (q.2 i).1) then (1 : ℂ) else 0) =
      F x y := by
  by_cases hex : ∃ q : (∀ j, R j) × (∀ i, R' i), (∀ j, SA j (x j - (q.1 j).1)) ∧ ∀ i, SB i (y i - (q.2 i).1)
  · obtain ⟨q₀, hx, hy⟩ := hex
    rw [Finset.sum_eq_single q₀]
    · rw [Finset.prod_eq_one fun j _ => if_pos (hx j), Finset.prod_eq_one fun i _ => if_pos (hy i), mul_one, mul_one]
      have h := hper (fun j => (q₀.1 j).1) (fun i => (q₀.2 i).1) (x - fun j => (q₀.1 j).1) (y - fun i => (q₀.2 i).1) hx hy
      rw [add_sub_cancel, add_sub_cancel] at h
      exact h.symm
    · intro q _ hne
      by_contra hz
      apply hne
      have h1 : ∀ j, SA j (x j - (q.1 j).1) := fun j => by
        by_contra h0
        apply hz
        rw [Finset.prod_eq_zero (Finset.mem_univ j) (if_neg h0)]; ring
      have h2 : ∀ i, SB i (y i - (q.2 i).1) := fun i => by
        by_contra h0
        apply hz
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (if_neg h0)]; ring
      refine Prod.ext (funext fun j => Subtype.ext ?_) (funext fun i => Subtype.ext ?_)
      · have := hSA j _ _ (hx j) (h1 j)
        rw [sub_sub_sub_cancel_left] at this
        exact hR3 j _ (q.1 j).2 _ (q₀.1 j).2 this
      · have := hSB i _ _ (hy i) (h2 i)
        rw [sub_sub_sub_cancel_left] at this
        exact hR3' i _ (q.2 i).2 _ (q₀.2 i).2 this
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_zero]
    · symm
      by_contra hne
      apply hex
      obtain ⟨sx, sy⟩ := hsupp hne
      choose r hr hrs using fun j => hR2 j (x j) (sx j)
      choose r' hr' hrs' using fun i => hR2' i (y i) (sy i)
      exact ⟨(fun j => ⟨r j, hr j⟩, fun i => ⟨r' i, hr' i⟩), hrs, hrs'⟩
    · intro q _
      by_contra hz
      apply hex
      refine ⟨q, fun j => ?_, fun i => ?_⟩
      · by_contra h0
        apply hz
        rw [Finset.prod_eq_zero (Finset.mem_univ j) (if_neg h0)]; ring
      · by_contra h0
        apply hz
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (if_neg h0)]; ring
end GlobalTheory.FunObj
