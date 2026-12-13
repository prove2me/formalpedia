-- Prove2me | solution 1 for Erdos910.Rudin.rudin_CH
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:51:44.793641+00:00
-- url     : https://prove2.me/submissions/0934f8c8-8382-4363-ab41-2dfecd55bcfd

import Mathlib
import Definitions.hex_1d.hex_9a.Def_Rudin_Construction
import Definitions.hex_ba.hex_f2.Def_Rudin_Continuum_Case2Tools
import Definitions.hex_29.hex_db.Def_Rudin_Continuum_Lemma4
import Theorems.hex_32.hex_f4.Thm_Erdos910_Rudin_isPreconnected_of_forall_separator
import Theorems.hex_13.hex_78.Thm_Erdos910_Rudin_RudinContinuum_exists_good
import Theorems.hex_13.hex_90.Thm_Erdos910_Rudin_RudinContinuum_exists_enum
import Theorems.hex_d4.hex_bc.Thm_Erdos910_Rudin_RudinContinuum_stage_inv
import Theorems.hex_73.hex_fa.Thm_Erdos910_Rudin_RudinContinuum_countable_M_diff
import Theorems.hex_65.hex_61.Thm_Erdos910_Rudin_isPreconnected_iInter_of_antitone
import Theorems.hex_6a.hex_42.Thm_Erdos910_Rudin_RudinSeq_abc_mem_I
import Theorems.hex_af.hex_81.Thm_Erdos910_Rudin_RudinSeq_eq_I_of_two
import Theorems.hex_16.hex_5b.Thm_Erdos910_Rudin_Plane_isSeparator_cut
import Theorems.hex_35.hex_43.Thm_Erdos910_Rudin_Plane_lemma1
import Theorems.hex_03.hex_8c.Thm_Erdos910_Rudin_Plane_lemma3_proof
import Theorems.hex_39.hex_d0.Thm_Erdos910_Rudin_Plane_case2ii_proof
import Theorems.hex_ec.hex_bc.Thm_Erdos910_Rudin_exists_sub_separator

section
open Set Metric Topology Cardinal Ordinal Order

namespace Erdos910.Rudin

section Card

variable {X : Type} [MetricSpace X] [TopologicalSpace.SeparableSpace X]

end Card

namespace RudinContinuum

variable {E : Type} [MetricSpace E] (R : RudinContinuum E)

theorem add_one_lt_omega1 {α : Ordinal.{0}} (h : α < ω₁) : α + 1 < ω₁ := by
  rw [← Order.succ_eq_add_one]
  rw [← ord_aleph] at h ⊢
  exact (isSuccLimit_ord aleph0_lt_aleph_one.le).succ_lt h

variable {R}

theorem step_spec {s : St E} (hs : R.Inv s) (t : R.Tgt) :
    R.Inv (step t s) ∧ Mono s (step t s) ∧ R.Handled t s (step t s) := by
  rw [step, dif_pos (exists_good hs t)]
  exact Classical.choose_spec (exists_good hs t)

variable (R)

variable {R} (g : Ordinal.{0} → R.Tgt)

theorem stage_add_one (α : Ordinal.{0}) : R.stage g (α + 1) = step (g α) (R.stage g α) := by
  simp [stage]

variable (R)

variable {R}

theorem M_subset : R.M g ⊆ R.I :=
  iUnion₂_subset fun α h => (stage_inv g α h).1.sub

variable {g}

theorem M_inter_calS (hg : ∀ t, ∃ α < ω₁, g α = t) {S : Set E} (hS : S ∈ R.𝒮) :
    (S ∩ R.M g).Nonempty := by
  obtain ⟨α, hα, hgα⟩ := hg (Sum.inr ⟨S, hS⟩)
  have h := (step_spec (stage_inv g α hα).1 (g α)).2.2
  rw [hgα] at h
  obtain ⟨x, hxS, hxA⟩ := h
  refine ⟨x, hxS, mem_iUnion₂.2 ⟨α + 1, add_one_lt_omega1 hα, ?_⟩⟩
  rw [stage_add_one, hgα]
  exact hxA

theorem M_inter_separator (hg : ∀ t, ∃ α < ω₁, g α = t) {F : Set E}
    (hF : IsSeparator R.I F) : (R.M g ∩ F).Nonempty := by
  obtain ⟨S, hS, hSF⟩ := R.𝒮_cofinal F hF
  obtain ⟨x, hxS, hxM⟩ := M_inter_calS hg hS
  exact ⟨x, hxM, hSF hxS⟩

theorem isPreconnected_M (hg : ∀ t, ∃ α < ω₁, g α = t) : IsPreconnected (R.M g) :=
  isPreconnected_of_forall_separator R.indec.1.1.isClosed (M_subset g)
    fun _ hF => M_inter_separator hg hF

theorem M_nontrivial (hg : ∀ t, ∃ α < ω₁, g α = t) : (R.M g).Nontrivial := by
  obtain ⟨S, T, hS, hT, hST⟩ := R.two_disjoint
  obtain ⟨x, hxM, hxS⟩ := M_inter_separator hg hS
  obtain ⟨y, hyM, hyT⟩ := M_inter_separator hg hT
  exact ⟨x, hxM, y, hyM, fun h => disjoint_left.1 hST hxS (h ▸ hyT)⟩

/-- **Rudin's theorem, from the interface.** Assuming CH, a `RudinContinuum` in a separable
metric space of cardinality at most `𝔠` contains a connected set `M` with at least two
points such that `M \ N` is countable for every connected `N ⊆ M` with at least two points. -/
theorem exists_rudin_set [TopologicalSpace.SeparableSpace E] (R : RudinContinuum E)
    (hE : #E ≤ 𝔠) (hCH : (ℵ₁ : Cardinal.{0}) = 𝔠) :
    ∃ M ⊆ R.I, IsConnected M ∧ M.Nontrivial ∧
      ∀ N ⊆ M, IsConnected N → N.Nontrivial → (M \ N).Countable := by
  obtain ⟨g, hg⟩ := R.exists_enum hE hCH
  exact ⟨R.M g, M_subset g, ⟨(M_nontrivial hg).nonempty, isPreconnected_M hg⟩,
    M_nontrivial hg, fun N hNM hN hNt => countable_M_diff hg hNM hN hNt⟩

end RudinContinuum

end Erdos910.Rudin
end

section
open Set Metric Topology

namespace Erdos910.Rudin

variable {E : Type} [MetricSpace E]

namespace Chain

variable (Γ : Chain E)

theorem isCompact_link {i : ℕ} (hi : i < Γ.len) : IsCompact (Γ.link i) := by
  obtain ⟨f, hf, -, hrange⟩ := Γ.isTwoCell i hi
  rw [← hrange]
  exact isCompact_range hf

theorem isConnected_link {i : ℕ} (hi : i < Γ.len) : IsConnected (Γ.link i) := by
  obtain ⟨f, hf, -, hrange⟩ := Γ.isTwoCell i hi
  rw [← hrange]
  exact isConnected_range hf

theorem disjoint_link {i j : ℕ} (hj : j < Γ.len) (hij : i + 1 < j) : Disjoint (Γ.link i) (Γ.link j) := by
  rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty,
    Γ.inter_nonempty_iff i (by omega) j hj]
  omega

theorem isCompact_star : IsCompact Γ.star :=
  (finite_lt_nat Γ.len).isCompact_biUnion fun _ hi => Γ.isCompact_link hi

theorem isPreconnected_star (h : 0 < Γ.len) : IsPreconnected Γ.star := by
  have : Γ.star = ⋃ n, Γ.link (min n (Γ.len - 1)) := by
    apply Subset.antisymm
    · refine iUnion₂_subset fun i hi => ?_
      rw [show i = min i (Γ.len - 1) by omega]
      exact subset_iUnion (fun n => Γ.link (min n (Γ.len - 1))) i
    · exact iUnion_subset fun n => subset_iUnion₂ (s := fun i (_ : i < Γ.len) => Γ.link i)
        (min n (Γ.len - 1)) (by omega)
  rw [this]
  refine IsPreconnected.iUnion_of_chain (fun n => (Γ.isConnected_link (by omega)).isPreconnected)
    fun n => ?_
  rw [Order.succ_eq_add_one]
  by_cases hn : n + 1 ≤ Γ.len - 1
  · rw [min_eq_left (by omega), min_eq_left hn]
    exact (Γ.inter_nonempty_iff n (by omega) (n + 1) (by omega)).2 (by omega)
  · rw [min_eq_right (by omega), min_eq_right (by omega), inter_self]
    exact (Γ.isConnected_link (by omega)).nonempty

variable {Γ}

theorem IsType.three_le {x y z : E} (h : Γ.IsType x y z) : 3 ≤ Γ.len := by
  obtain ⟨-, i, hi, hil, -⟩ := h
  omega

theorem IsType.ne {x y z : E} (h : Γ.IsType x y z) : x ≠ z := by
  have h3 := h.three_le
  have hd := Γ.disjoint_link (i := 0) (j := Γ.len - 1) (by omega) (by omega)
  rintro rfl
  rcases h.ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hd.le_bot ⟨h1, h2⟩
  · exact hd.le_bot ⟨h1, h2⟩

end Chain

namespace RudinSeq

variable (Q : RudinSeq E)

theorem type_mod (N : ℕ) : (Q.Γ (3 * N)).IsType Q.a Q.b Q.c ∧
    (Q.Γ (3 * N + 1)).IsType Q.b Q.c Q.a ∧ (Q.Γ (3 * N + 2)).IsType Q.c Q.a Q.b := by
  have h0 := Q.type (3 * N)
  have h1 := Q.type (3 * N + 1)
  have h2 := Q.type (3 * N + 2)
  unfold CycType at h0 h1 h2
  rw [show 3 * N % 3 = 0 by omega] at h0
  rw [show (3 * N + 1) % 3 = 1 by omega] at h1
  rw [show (3 * N + 2) % 3 = 2 by omega] at h2
  exact ⟨h0, h1, h2⟩

theorem three_le_len (n : ℕ) : 3 ≤ (Q.Γ n).len := by
  have h := Q.type n
  unfold CycType at h
  split at h <;> exact h.three_le

theorem star_antitone : Antitone fun n => (Q.Γ n).star :=
  antitone_nat_of_succ_le fun n => (Q.nested n).trans interior_subset

theorem I_subset_star (n : ℕ) : Q.I ⊆ (Q.Γ n).star := iInter_subset _ n

theorem isCompact_I : IsCompact Q.I :=
  (Q.Γ 0).isCompact_star.of_isClosed_subset
    (isClosed_iInter fun n => (Q.Γ n).isCompact_star.isClosed) (Q.I_subset_star 0)

theorem isConnected_I : IsConnected Q.I :=
  ⟨⟨Q.a, Q.abc_mem_I.1⟩, isPreconnected_iInter_of_antitone Q.star_antitone
    (fun n => (Q.Γ n).isCompact_star)
    (fun n => (Q.Γ n).isPreconnected_star (by have := Q.three_le_len n; omega))⟩

theorem isContinuum_I : IsContinuum Q.I := ⟨Q.isCompact_I, Q.isConnected_I⟩

/-- **Rudin 1.3.** `I` is an indecomposable continuum. -/
theorem isIndecomposable_I : IsIndecomposable Q.I := by
  refine ⟨Q.isContinuum_I, fun A B hA hB hAB => ?_⟩
  have hAI : A ⊆ Q.I := hAB ▸ subset_union_left
  have hBI : B ⊆ Q.I := hAB ▸ subset_union_right
  have hA' := Q.eq_I_of_two hA.1.isClosed hA.2.isPreconnected hAI
  have hB' := Q.eq_I_of_two hB.1.isClosed hB.2.isPreconnected hBI
  obtain ⟨ha, hb, hc⟩ := Q.abc_mem_I
  rw [← hAB] at ha hb hc
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc <;> tauto

/-- `a`, `b`, `c` are distinct. -/
theorem abc_ne : Q.a ≠ Q.b ∧ Q.b ≠ Q.c ∧ Q.a ≠ Q.c :=
  ⟨((Q.type_mod 0).2.1.ne).symm, ((Q.type_mod 0).2.2.ne).symm, (Q.type_mod 0).1.ne⟩

/-- `I` has more than one point. -/
theorem nontrivial_I : Q.I.Nontrivial :=
  ⟨Q.a, Q.abc_mem_I.1, Q.c, Q.abc_mem_I.2.2, Q.abc_ne.2.2⟩

end RudinSeq

end Erdos910.Rudin
end

section
open Set Metric Topology

namespace Erdos910.Rudin

namespace Chains

variable {E : Type} [MetricSpace E]

theorem Stage.disjoint_cut (S : Stage E) {x₀ x₁ : ℝ} (h0 : 0 ≤ x₀) (h0L : x₀ ≤ S.L) (h1 : 0 ≤ x₁)
    (h1L : x₁ ≤ S.L) (hne : x₀ ≠ x₁) : Disjoint (S.cut x₀) (S.cut x₁) := by
  rw [disjoint_iff_inter_eq_empty, Stage.cut, Stage.cut,
    ← S.emb.inj.image_inter (prod_mono (singleton_subset_iff.2 ⟨h0, h0L⟩) subset_rfl)
      (prod_mono (singleton_subset_iff.2 ⟨h1, h1L⟩) subset_rfl), image_eq_empty]
  ext ⟨x, y⟩
  simp only [mem_inter_iff, mem_prod, mem_singleton_iff, mem_empty_iff_false, iff_false]
  rintro ⟨⟨rfl, -⟩, ⟨h, -⟩⟩
  exact hne h

end Chains

namespace Plane

open Chains

/-- There are two disjoint separating sets. -/
theorem exists_disjoint_separators :
    ∃ S T, IsSeparator Q.I S ∧ IsSeparator Q.I T ∧ Disjoint S T := by
  have h3 : (3 : ℝ) ≤ (stage 0).L := by exact_mod_cast (show 3 ≤ (stage 0).L by have := (stage 0).lt; have := (stage 0).one_le; omega)
  refine ⟨_, _, isSeparator_cut (x₀ := 5 / 4) (by norm_num) (by linarith),
    isSeparator_cut (x₀ := 7 / 4) (by norm_num) (by linarith), ?_⟩
  exact ((stage 0).disjoint_cut (by norm_num) (by linarith) (by norm_num) (by linarith)
    (by norm_num)).mono inter_subset_right inter_subset_right

end Plane

end Erdos910.Rudin
end

section
open Set Metric Topology

namespace Erdos910.Rudin

noncomputable section

variable {E : Type} [MetricSpace E]

namespace Lemma4

variable {ι : Type*} (c : ι → Set E)

variable {c}

end Lemma4

namespace RudinSeq

variable (Q : RudinSeq E)

instance : Countable (Section Q) := by
  refine Function.Injective.countable (f := fun U : Section Q => (U.k, U.i, U.j)) ?_
  intro U V h
  cases U
  cases V
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  rfl

theorem isClosed_I : IsClosed Q.I :=
  isClosed_iInter fun n => (Q.Γ n).isCompact_star.isClosed

/-- **Lemma 4.** There is a collection `𝒮` of separating sets such that every separating set
contains a member of `𝒮`, and every member of `𝒮` has property (2) of Lemma 4. -/
theorem lemma4 : ∃ 𝒮 : Set (Set E), (∀ S ∈ 𝒮, IsSeparator Q.I S) ∧
    (∀ R, IsSeparator Q.I R → ∃ S ∈ 𝒮, S ⊆ R) ∧ (∀ S ∈ 𝒮, Q.Lemma4Prop S) := by
  refine ⟨{S | IsSeparator Q.I S ∧ Q.Lemma4Prop S}, fun S hS => hS.1, fun R hR => ?_,
    fun S hS => hS.2⟩
  obtain ⟨S, hSR, hS, D, F, h1, h2, h3, h4⟩ := exists_sub_separator Q.isClosed_I
    (Section.carrier (Q := Q)) (fun U => ⟨interior U.links, isOpen_interior, rfl⟩) hR
  exact ⟨S, ⟨hS, D, F, h1, h2, h3, h4⟩, hSR⟩

end RudinSeq

end

end Erdos910.Rudin
end

section
open Set Cardinal

namespace Erdos910.Rudin

theorem mk_plane_le : #(EuclideanSpace ℝ (Fin 2)) ≤ 𝔠 := by
  rw [Cardinal.mk_congr (EuclideanSpace.equiv (Fin 2) ℝ).toEquiv, mk_arrow, mk_real,
    Cardinal.lift_id, mk_fin, Cardinal.lift_natCast]
  exact power_nat_le aleph0_le_continuum

/-- **Rudin's theorem (conditional on a `RudinContinuum` in the plane).** -/
theorem rudin_CH_of_rudinContinuum (R : RudinContinuum (EuclideanSpace ℝ (Fin 2))) :
    ((ℵ₁ : Cardinal.{0}) = 𝔠) → ∃ M : Set (EuclideanSpace ℝ (Fin 2)), IsConnected M ∧
      M.Nontrivial ∧ ∀ N ⊆ M, IsConnected N → N.Nontrivial → (M \ N).Countable := by
  intro hCH
  obtain ⟨M, -, hM⟩ := R.exists_rudin_set mk_plane_le hCH
  exact ⟨M, hM⟩

end Erdos910.Rudin
end

section
open Set Metric Topology Cardinal

universe u

namespace Erdos910.Rudin

variable {E : Type} [MetricSpace E]

theorem Chain.IsType.mem_star {Γ : Chain E} {x y z : E} (h : Γ.IsType x y z) :
    x ∈ Γ.star ∧ y ∈ Γ.star ∧ z ∈ Γ.star := by
  obtain ⟨hxz, i, hi0, hilen, hy⟩ := h
  have h0 : 0 < Γ.len := by omega
  have hl : Γ.len - 1 < Γ.len := by omega
  have mem : ∀ {w : E} {m : ℕ}, m < Γ.len → w ∈ interior (Γ.link m) → w ∈ Γ.star :=
    fun hm hw => mem_iUnion₂.2 ⟨_, hm, interior_subset hw⟩
  refine ⟨?_, mem (by omega) hy, ?_⟩
  · rcases hxz with ⟨hx, -⟩ | ⟨-, hx⟩
    exacts [mem h0 hx, mem hl hx]
  · rcases hxz with ⟨-, hz⟩ | ⟨hz, -⟩
    exacts [mem hl hz, mem h0 hz]

namespace RudinSeq

variable (Q : RudinSeq E)

theorem abc_mem_star (n : ℕ) : Q.a ∈ (Q.Γ n).star ∧ Q.b ∈ (Q.Γ n).star ∧ Q.c ∈ (Q.Γ n).star := by
  have h := Q.type n
  unfold CycType at h
  split at h
  · exact h.mem_star
  · obtain ⟨hb, hc, ha⟩ := h.mem_star; exact ⟨ha, hb, hc⟩
  · obtain ⟨hc, ha, hb⟩ := h.mem_star; exact ⟨ha, hb, hc⟩

theorem bad_subset_I : Q.bad ⊆ Q.I := by
  rintro x (rfl | rfl | rfl) <;> refine mem_iInter.2 fun n => ?_
  exacts [(Q.abc_mem_star n).1, (Q.abc_mem_star n).2.1, (Q.abc_mem_star n).2.2]

end RudinSeq

namespace Plane

open RudinSeq (Section)

/-- Rudin's continuum, packaged with Lemmas 1, 3, 4 and the Case 2(ii) claim. -/
noncomputable def rudinContinuum : RudinContinuum Plane.E where
  I := Q.I
  indec := Q.isIndecomposable_I
  nontrivial := Q.nontrivial_I
  bad := Q.bad
  bad_sub := Q.bad_subset_I
  bad_countable := ((finite_singleton _).insert _ |>.insert _).countable
  Sct := Section Q
  carrier := Section.carrier
  sec_open U := ⟨interior U.links, isOpen_interior, rfl⟩
  IsStrip := Section.IsStrip
  G := Q.G
  𝒮 := Classical.choose Q.lemma4
  𝒮_sep := (Classical.choose_spec Q.lemma4).1
  𝒮_cofinal := (Classical.choose_spec Q.lemma4).2.1
  two_disjoint := exists_disjoint_separators
  lemma1 := fun _ hS _ h𝒦 hK => lemma1 hS h𝒦 hK
  lemma3 := by
    intro A B hA hB hAB hcomp hc hbad h2
    obtain ⟨T, hT, hTA, hTS⟩ := lemma3_proof hB hcomp hc hbad h2
    refine ⟨T, hT, hTA, fun S hS hSB U hU => ?_⟩
    obtain ⟨V, hV, hVU, hVST⟩ := hTS S hS hSB U hU
    refine ⟨V, hV, hVU, ?_⟩
    rw [← hVST, inter_comm S]
  lemma5 := fun _ _ W hB _ hW S hS hSA =>
    case2ii_proof hB W hW ((Classical.choose_spec Q.lemma4).1 S hS)
      ((Classical.choose_spec Q.lemma4).2.2 S hS) hSA

end Plane

/-- CH in any universe gives CH in `Type`: `Cardinal.lift` preserves `ℵ₁` and `𝔠`. -/
theorem ch_zero_of_ch (h : (ℵ₁ : Cardinal.{u}) = 𝔠) : (ℵ₁ : Cardinal.{0}) = 𝔠 := by
  apply Cardinal.lift_injective.{u, 0}
  simpa using h

end Erdos910.Rudin
end

open Set Metric Topology Cardinal
open Erdos910
open Erdos910.Rudin
variable {E : Type} [MetricSpace E]
theorem solution : (ℵ₁ = 𝔠) → ∃ M : Set (EuclideanSpace ℝ (Fin 2)), IsConnected M ∧
    M.Nontrivial ∧ ∀ N ⊆ M, IsConnected N → N.Nontrivial → (M \ N).Countable := fun h =>
  rudin_CH_of_rudinContinuum Plane.rudinContinuum (ch_zero_of_ch h)
