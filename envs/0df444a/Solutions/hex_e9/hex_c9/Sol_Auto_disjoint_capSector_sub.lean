-- Prove2me | solution 1 for Auto.disjoint_capSector_sub
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:35:29.301066+00:00
-- url     : https://prove2.me/submissions/6d7cb652-237a-4978-998c-1206160679df

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ
public import Theorems.hex_ce.hex_a0.Thm_Auto_le_neg_Qform_of_far
public import Theorems.hex_01.hex_ae.Thm_Auto_abs_Qform_le_of_mem_sub_self

set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open EuclideanSpace
open scoped Pointwise
namespace Auto
theorem _root_.solution {w : ℝ} (hw : 0 < w) {I J K : Set ℝ}
    (hI : ∀ s ∈ I, ∀ t ∈ I, |s - t| ≤ w)
    (hJK : ∀ s ∈ J, ∀ t ∈ K, 10 * w ≤ |s - t|) :
    Disjoint (capSector w I - capSector w I) (capSector w J - capSector w K) := by
  rw [Set.disjoint_left]
  intro ξ hleft hright
  have h1 : |Qform ξ| ≤ 6 * w ^ 2 := abs_Qform_le_of_mem_sub_self hw hI ξ hleft
  obtain ⟨p, ⟨r, t, u, hr, hr2, ht, hu, rfl⟩, q, ⟨r', t', u', hr', hr'2, ht', hu', rfl⟩, rfl⟩ :=
    Set.mem_sub.mp hright
  have h2 : 98 * w ^ 2 ≤ -Qform (Phi r t u - Phi r' t' u') :=
    le_neg_Qform_of_far hw hr hr2 hr' hr'2 hu hu' (hJK t ht t' ht')
  have h3 := neg_abs_le (Qform (Phi r t u - Phi r' t' u'))
  nlinarith [hw, sq_nonneg w]
end Auto
