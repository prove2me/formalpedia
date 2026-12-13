-- Prove2me | solution 1 for Erdos910.Rudin.Plane.eventually_disjoint
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:30:42.821723+00:00
-- url     : https://prove2.me/submissions/5a1b044e-d717-43db-a54d-3f2b375dba2d

import Mathlib
import Definitions.hex_1d.hex_9a.Def_Rudin_Construction
import Definitions.hex_dc.hex_cb.Def_Rudin_Continuum_Subcontinua

open Set Metric Topology Fin.CommRing
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)
theorem solution {F : Set E} (hF : IsClosed F) {z : E} (hz : z ∉ F) :
    ∃ n₀ : ℕ, ∀ t, n₀ ≤ t → ∀ i < (stage t).L, z ∈ (stage t).φ '' slink i →
      Disjoint ((stage t).φ '' slink i) F := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hF.isOpen_compl z hz
  obtain ⟨n₀, hn₀⟩ := exists_nat_one_div_lt hε
  refine ⟨n₀, fun t ht i hi hzi => ?_⟩
  have hbdd : Bornology.IsBounded ((stage t).φ '' slink i) :=
    ((isCompact_slink i).image_of_continuousOn
      ((stage t).emb.cont.mono (slink_subset_rect hi))).isBounded
  have hd : diam ((stage t).φ '' slink i) < 1 / ((t : ℝ) + 1) := Q.diam_lt t i hi
  have htn : 1 / ((t : ℝ) + 1) ≤ 1 / ((n₀ : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right ht 1)
  refine disjoint_left.2 fun w hw hwF => hball ?_ hwF
  rw [mem_ball]
  have := dist_le_diam_of_mem hbdd hw hzi
  linarith
