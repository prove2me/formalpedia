-- Prove2me | solution 1 for Erdos910.Rudin.RudinSeq.I_inter_link_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:35:06.503476+00:00
-- url     : https://prove2.me/submissions/89fab98f-272e-42c4-af5b-fdce1e7e57dc

import Mathlib
import Definitions.hex_ae.hex_59.Def_Rudin_Continuum_Product
import Theorems.hex_65.hex_61.Thm_Erdos910_Rudin_isPreconnected_iInter_of_antitone
import Theorems.hex_92.hex_d5.Thm_Erdos910_Rudin_Chain_inter_link_nonempty
import Theorems.hex_47.hex_d1.Thm_Erdos910_Rudin_Chain_IsType_inter_link_nonempty
import Theorems.hex_6a.hex_42.Thm_Erdos910_Rudin_RudinSeq_abc_mem_I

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

theorem isConnected_I : IsConnected Q.I :=
  ⟨⟨Q.a, Q.abc_mem_I.1⟩, isPreconnected_iInter_of_antitone Q.star_antitone
    (fun n => (Q.Γ n).isCompact_star)
    (fun n => (Q.Γ n).isPreconnected_star (by have := Q.three_le_len n; omega))⟩

end RudinSeq

end Erdos910.Rudin
end

open Set Metric Topology Fin.CommRing
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.RudinSeq
variable {E : Type} [MetricSpace E] (Q : RudinSeq E)
theorem solution (n : ℕ) {i : ℕ} (hi : i < (Q.Γ n).len) :
    (Q.I ∩ (Q.Γ n).link i).Nonempty := by
  have hpc := Q.isConnected_I.isPreconnected
  obtain ⟨ha, hb, hc⟩ := Q.abc_mem_I
  obtain ⟨N, r, hr, rfl⟩ : ∃ N r, r < 3 ∧ n = 3 * N + r :=
    ⟨n / 3, n % 3, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 3).symm⟩
  interval_cases r
  · exact (Q.type_mod N).1.inter_link_nonempty hpc (Q.I_subset_star _) ha hc hi
  · exact (Q.type_mod N).2.1.inter_link_nonempty hpc (Q.I_subset_star _) hb ha hi
  · exact (Q.type_mod N).2.2.inter_link_nonempty hpc (Q.I_subset_star _) hc hb hi
