-- Prove2me | solution 1 for KrennGu.StrongRigidity.solution_has_bounded_active_pure_incidences
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-12-18T20:35:08.507979+00:00
-- url     : https://prove2.me/submissions/c2c442da-f6e5-40e3-bc1c-fd9504576f33

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finsupp.Lex
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_58.hex_ef.Def_KrennGu_EqSystem
import Definitions.hex_72.hex_ce.Def_KrennGu_StrongRigidity
import Theorems.hex_00.hex_ca.Thm_KrennGu_StrongRigidity_active_pure_forces_low
import Theorems.hex_51.hex_49.Thm_KrennGu_StrongRigidity_strong_pure_edge_rigidity_d_eq_n_sub_2

open scoped BigOperators
set_option autoImplicit false

namespace KrennGu.StrongRigidity

section MatrixLemmas

variable {F : Type*} [Field F] {D : ℕ}
/-- Two actual-column identities and one pure column force a single
off-diagonal entry in the unlocked block and two nonzero rows in the other
locked column. This local algebra works over every field. -/
theorem pure_column_spike
    (M : Fin D → Fin D → F) (A B : Fin D → F)
    (c d : Fin D) (hcd : c ≠ d)
    (hc : ActualColumnIdentity M A c)
    (hd : ActualColumnIdentity M B d)
    (hA : ∀ j, j ≠ c → A j = 0)
    (hM : ∃ j k, M j k ≠ 0) :
    (∀ j k, (j ≠ c ∨ k ≠ d) → M j k = 0) ∧
    M c d ≠ 0 ∧ B c ≠ 0 ∧ B d ≠ 0 ∧
    (∀ j, j ≠ c → j ≠ d → B j = 0) := by
  obtain ⟨P, C, hP, _, q, heq⟩ := hc
  obtain ⟨P', C', hP', hC', q', heq'⟩ := hd
  have hrow : ∀ j, j ≠ c → ∀ k, M j k = 0 := by
    intro j hj k
    have h := heq j k
    simp only [hA j hj, zero_mul, add_zero, hj, false_and, if_false] at h
    exact (mul_eq_zero.mp h).resolve_right hP
  have hdd : B d * q' d = C' := by
    have h := heq' d d
    simpa [hrow d hcd.symm] using h
  have hBd : B d ≠ 0 := left_ne_zero_of_mul (hdd ▸ hC')
  have hqd : q' d ≠ 0 := right_ne_zero_of_mul (hdd ▸ hC')
  have hq0 : ∀ k, k ≠ d → q' k = 0 := by
    intro k hk
    have h := heq' d k
    simp only [hrow d hcd.symm k, zero_mul, zero_add, hk, and_false,
      if_false] at h
    exact (mul_eq_zero.mp h).resolve_left hBd
  have hcol : ∀ k, k ≠ d → M c k = 0 := by
    intro k hk
    have h := heq' c k
    simp only [hq0 k hk, mul_zero, add_zero, hcd, false_and, if_false] at h
    exact (mul_eq_zero.mp h).resolve_right hP'
  have hsupp : ∀ j k, (j ≠ c ∨ k ≠ d) → M j k = 0 := by
    intro j k hjk
    by_cases hj : j = c
    · subst j
      exact hcol k (hjk.resolve_left (fun h => h rfl))
    · exact hrow j hj k
  have hm : M c d ≠ 0 := by
    intro h0
    obtain ⟨j, k, hjk⟩ := hM
    by_cases hj : j = c
    · subst j
      by_cases hk : k = d
      · subst k; exact hjk h0
      · exact hjk (hcol k hk)
    · exact hjk (hrow j hj k)
  have hBc : B c ≠ 0 := by
    intro h0
    have h := heq' c d
    simp only [h0, zero_mul, add_zero, hcd, false_and, if_false] at h
    exact mul_ne_zero hm hP' h
  refine ⟨hsupp, hm, hBc, hBd, ?_⟩
  intro j hjc hjd
  have h := heq' j d
  simp only [hrow j hjc d, zero_mul, zero_add, hjd, false_and, if_false] at h
  exact (mul_eq_zero.mp h).resolve_right hqd

/-- A matrix supported in row `d` with a nonzero `(d,d)` entry cannot
have an actual-column identity with a distinct nonzero spike at `(c,c)`.
This is the opposite-endpoint obstruction. -/
theorem row_supported_no_other_spike
    (M : Fin D → Fin D → F) (A : Fin D → F)
    (c d : Fin D) (hcd : c ≠ d)
    (hrow : ∀ j k, j ≠ d → M j k = 0)
    (hdd : M d d ≠ 0) : ¬ ActualColumnIdentity M A c := by
  rintro ⟨P, C, hP, hC, q, heq⟩
  have hcc : A c * q c = C := by
    have h := heq c c
    simpa [hrow c c hcd] using h
  have hAc : A c ≠ 0 := left_ne_zero_of_mul (hcc ▸ hC)
  have hqd : q d = 0 := by
    have h := heq c d
    simp only [hrow c d hcd, zero_mul, zero_add, hcd.symm, and_false,
      if_false] at h
    exact (mul_eq_zero.mp h).resolve_left hAc
  have h := heq d d
  simp only [hqd, mul_zero, add_zero, hcd.symm, false_and, if_false] at h
  exact mul_ne_zero hdd hP h

end MatrixLemmas

variable {F : Type*} [Field F] {N : ℕ}
/-- The locked injection and its one unlocked complement exhaust all
neighbors. No support assumption is needed for this finite cardinality fact. -/
theorem LocalData.neighbor_cases (hN : 3 ≤ N)
    {W : WeightsN N (N - 2) F} {u : Fin N} (data : LocalData W u)
    (z : Fin N) (hzu : z ≠ u) :
    z = data.unlocked ∨ ∃ c, (data.locked c).1 = z := by
  classical
  by_contra h
  push Not at h
  obtain ⟨hzw, hnlock⟩ := h
  let lockedSet : Finset (Fin N) := Finset.univ.image (fun c => (data.locked c).1)
  have hcard : lockedSet.card = N - 2 := by
    rw [Finset.card_image_of_injective _
      (fun c d h => data.locked.injective (Subtype.ext h)), Finset.card_fin]
  have hsubset : lockedSet ⊆ ((Finset.univ.erase u).erase data.unlocked).erase z := by
    intro x hx
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hx
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨hnlock c, data.locked_ne_unlocked c, (data.locked c).2⟩
  have hlt := Finset.card_le_card hsubset
  have hwm : data.unlocked ∈ (Finset.univ : Finset (Fin N)).erase u := by
    simp [data.unlocked_ne]
  have hzm : z ∈ ((Finset.univ : Finset (Fin N)).erase u).erase data.unlocked := by
    simp [hzw, hzu]
  rw [hcard, Finset.card_erase_of_mem hzm, Finset.card_erase_of_mem hwm,
    Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_fin] at hlt
  omega
theorem LocalData.unlocked_nonzero_of_active
    {W : WeightsN N (N - 2) F} {u : Fin N} (data : LocalData W u)
    (c : Fin (N - 2)) (hc : c ∈ data.active) :
    ∃ j k, W (mkEdge u data.unlocked j k) ≠ 0 := by
  classical
  by_contra h
  push Not at h
  have he := data.zero_active h
  rw [he] at hc
  exact Finset.notMem_empty c hc

/-- At a two-active vertex, an inactive color row is isolated to its own
pure locked edge. This is the formal local input to matching uniqueness. -/
theorem LocalData.inactive_row_isolated (hN : 3 ≤ N)
    {W : WeightsN N (N - 2) F} {u : Fin N} (data : LocalData W u)
    (hcard : data.active.card = 2) (c : Fin (N - 2)) (hc : c ∉ data.active)
    (v : Fin N) (hvu : v ≠ u) (hvc : v ≠ (data.locked c).1)
    (k : Fin (N - 2)) : W (mkEdge u v c k) = 0 := by
  classical
  rcases data.neighbor_cases hN v hvu with rfl | ⟨d, hd⟩
  · exact data.unlocked_support hcard c k (Or.inl hc)
  · rw [← hd]
    by_cases hkd : k = d
    · subst k
      by_cases hda : d ∈ data.active
      · exact data.locked_support hcard d hda c hc
      · have hcd : c ≠ d := by
          intro h
          exact hvc (hd.symm.trans (congrArg (fun x => (data.locked x).1) h.symm))
        exact (data.inactive_pure d hda).1 c d (Or.inl hcd)
    · exact (data.locking d).1 c k hkd

/-- There cannot be two distinct active locked edges that are both pure.
The identity's dependence on the actual locked column is essential. -/
theorem LocalData.at_most_one_pure_active
    {W : WeightsN N (N - 2) F} {u : Fin N} (data : LocalData W u)
    (c d : Fin (N - 2)) (hc : c ∈ data.active) (hd : d ∈ data.active)
    (hpc : PureEdge W u (data.locked c).1 c)
    (hpd : PureEdge W u (data.locked d).1 d) : c = d := by
  by_contra hcd
  have h := pure_column_spike
    (fun j k => W (mkEdge u data.unlocked j k))
    (fun j => W (mkEdge u (data.locked c).1 j c))
    (fun j => W (mkEdge u (data.locked d).1 j d)) c d hcd
    (data.coefficient c hc) (data.coefficient d hd)
    (fun j hj => hpc.1 j c (Or.inl hj))
    (data.unlocked_nonzero_of_active c hc)
  exact h.2.2.1 (hpd.1 c d (Or.inl hcd))

/-- The unlocked edge of a two-active vertex cannot be pure in any color. -/
theorem LocalData.two_active_unlocked_not_pure
    {W : WeightsN N (N - 2) F} {u : Fin N} (data : LocalData W u)
    (hcard : data.active.card = 2) : ¬ ∃ e, PureEdge W u data.unlocked e := by
  classical
  rintro ⟨e, he⟩
  obtain ⟨d, hd, hde⟩ := Finset.exists_mem_ne (by omega : 1 < data.active.card) e
  exact row_supported_no_other_spike
    (fun j k => W (mkEdge u data.unlocked j k))
    (fun j => W (mkEdge u (data.locked d).1 j d)) d e hde
    (fun j k hj => he.1 j k (Or.inl hj)) he.2 (data.coefficient d hd)

theorem localData_exists [Infinite F] (hN : 6 ≤ N)
    (W : WeightsN N (N - 2) F) (hW : EqSystemN N (N - 2) W)
    (u : Fin N) : Nonempty (LocalData W u) := by
  obtain ⟨v, w, hw, hvw, S, hcard, hlock, hpure, hsupp, hlsupp, hzero, hcoef⟩ :=
    strong_pure_edge_rigidity_d_eq_n_sub_2 hN W hW u
  exact ⟨⟨v, w, hw, hvw, S, hcard, hlock, hpure, hsupp, hlsupp, hzero, hcoef⟩⟩

noncomputable def chooseLocalData [Infinite F] (hN : 6 ≤ N)
    (W : WeightsN N (N - 2) F) (hW : EqSystemN N (N - 2) W) :
    ∀ u : Fin N, LocalData W u :=
  fun u => Classical.choice (localData_exists hN W hW u)

theorem PureEdge.symm {W : WeightsN N (N - 2) F} {u v : Fin N}
    {c : Fin (N - 2)} (hp : PureEdge W u v c) (huv : u ≠ v) :
    PureEdge W v u c := by
  constructor
  · intro j k hjk
    rw [mkEdge_symm v u j k huv.symm]
    exact hp.1 k j (hjk.elim Or.inr Or.inl)
  · rw [mkEdge_symm v u c c huv.symm]
    exact hp.2

noncomputable def nonpureNeighbors (W : WeightsN N (N - 2) F)
    (u : Fin N) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter (fun v => v ≠ u ∧ ¬ ∃ c, PureEdge W u v c)

noncomputable def activePureVertices (W : WeightsN N (N - 2) F)
    (data : ∀ u : Fin N, LocalData W u) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter (fun u => (data u).active.card = 2 ∧
    ∃ c ∈ (data u).active, PureEdge W u ((data u).locked c).1 c)

/-- Every non-pure neighbor is either the unlocked neighbor or one of the
active locked neighbors. In particular a low-active vertex has at most two. -/
theorem LocalData.nonpureNeighbors_card_le (hN : 3 ≤ N)
    {W : WeightsN N (N - 2) F} {u : Fin N} (data : LocalData W u) :
    (nonpureNeighbors W u).card ≤ data.active.card + 1 := by
  classical
  have hsub : nonpureNeighbors W u ⊆
      insert data.unlocked (data.active.image (fun c => (data.locked c).1)) := by
    intro v hv
    obtain ⟨hvu, hnp⟩ := (Finset.mem_filter.mp hv).2
    rcases data.neighbor_cases hN v hvu with rfl | ⟨c, hc⟩
    · exact Finset.mem_insert_self _ _
    · have hca : c ∈ data.active := by
        by_contra hnot
        apply hnp
        refine ⟨c, ?_⟩
        rw [← hc]
        exact data.inactive_pure c hnot
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨c, hca, hc⟩)
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1))

/-- Every two-active vertex with a pure active edge can be charged to a
non-pure edge incident to a low-active vertex. -/
theorem activePureVertices_subset (hN : 3 ≤ N)
    (W : WeightsN N (N - 2) F) (data : ∀ u : Fin N, LocalData W u) :
    activePureVertices W data ⊆
      (lowActiveVertices data).biUnion (nonpureNeighbors W) := by
  classical
  intro u hu
  obtain ⟨htwo, c, hc, hp⟩ := (Finset.mem_filter.mp hu).2
  obtain ⟨d, hd, hdc⟩ := Finset.exists_mem_ne (by omega : 1 < (data u).active.card) c
  let z := ((data u).locked d).1
  have hz : z ≠ u := ((data u).locked d).2
  obtain ⟨hlow, _, _, _, _, _, hnonpure⟩ :=
    active_pure_forces_low hN W data u c d hdc.symm hc hd hp
  apply Finset.mem_biUnion.mpr
  refine ⟨z, ?_, ?_⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, hlow⟩
  · apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ u, hz.symm, ?_⟩
    rintro ⟨e, he⟩
    exact hnonpure ⟨e, he.symm hz⟩

/-- Aggregate counting form of the active-pure-edge forcing lemma. -/
theorem activePureVertices_card_le (hN : 3 ≤ N)
    (W : WeightsN N (N - 2) F) (data : ∀ u : Fin N, LocalData W u) :
    (activePureVertices W data).card ≤ 2 * (lowActiveVertices data).card := by
  classical
  calc
    (activePureVertices W data).card ≤
        ((lowActiveVertices data).biUnion (nonpureNeighbors W)).card :=
      Finset.card_le_card (activePureVertices_subset hN W data)
    _ ≤ ∑ z ∈ lowActiveVertices data, (nonpureNeighbors W z).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _z ∈ lowActiveVertices data, 2 := by
      apply Finset.sum_le_sum
      intro z hz
      have hzlow := (Finset.mem_filter.mp hz).2
      exact ((data z).nonpureNeighbors_card_le hN).trans (by omega)
    _ = 2 * (lowActiveVertices data).card := by simp [Nat.mul_comm]

/-- The source vertex determines a pure active incidence, since it can
have at most one pure active color. -/
theorem activePureIncidences_card_le_vertices
    (W : WeightsN N (N - 2) F) (data : ∀ u : Fin N, LocalData W u) :
    (activePureIncidences W data).card ≤ (activePureVertices W data).card := by
  classical
  apply Finset.card_le_card_of_injOn Prod.fst
  · rintro ⟨u, c⟩ huc
    obtain ⟨htwo, hc, hp⟩ := (Finset.mem_filter.mp huc).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, htwo, c, hc, hp⟩
  · rintro ⟨u, c⟩ huc ⟨v, d⟩ hvd huv
    change u = v at huv
    subst v
    obtain ⟨_, hc, hpc⟩ := (Finset.mem_filter.mp huc).2
    obtain ⟨_, hd, hpd⟩ := (Finset.mem_filter.mp hvd).2
    exact Prod.ext rfl ((data u).at_most_one_pure_active c d hc hd hpc hpd)

/-- At most `2b` pure active incidences can occur at two-active vertices,
where `b` is the number of low-active vertices. This is the aggregate
edge-loss bound used by the analytic density argument. -/
theorem activePureIncidences_card_le (hN : 3 ≤ N)
    (W : WeightsN N (N - 2) F) (data : ∀ u : Fin N, LocalData W u) :
    (activePureIncidences W data).card ≤ 2 * (lowActiveVertices data).card :=
  (activePureIncidences_card_le_vertices W data).trans
    (activePureVertices_card_le hN W data)

end KrennGu.StrongRigidity

open KrennGu KrennGu.StrongRigidity in
theorem solution {F : Type*} [Field F] {N : ℕ} [Infinite F]
    (hN : 6 ≤ N) (W : WeightsN N (N - 2) F)
    (hW : EqSystemN N (N - 2) W) :
    ∃ data : ∀ u : Fin N, LocalData W u,
      (activePureIncidences W data).card ≤ 2 * (lowActiveVertices data).card := by
  let data := chooseLocalData hN W hW
  exact ⟨data, activePureIncidences_card_le (by omega) W data⟩
