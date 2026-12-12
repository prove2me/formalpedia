-- Prove2me | Theorems.hex_2f.hex_11.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_sampled_execution_bundle_04
-- name    : AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_04
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-11T23:41:46.314398+00:00
-- url     : https://prove2.me/theorems/2f11c275-49a5-55d2-b27e-08f92c51ffe3
-- title:
--   Sampled output bounds and machine dispatch
-- statement:
--   The reference live run obeys its deletion bound. A coupled yield meets the output and work bounds. The RAM constructs the forest and dispatches each repair correctly.

import Definitions.hex_0f.hex_e9.Def_AdaptiveRefresh_Main_RAMRepairLayout
import Theorems.hex_c4.hex_84.Thm_AdaptiveRefresh_Main_RAMImplementation_forestLeafTablesCode_correct
import Theorems.hex_fb.hex_12.Thm_AdaptiveRefresh_Main_RAMImplementation_halves_after_refresh_length
import Theorems.hex_5c.hex_86.Thm_AdaptiveRefresh_Main_RAMImplementation_packed_sampled_degree
import Theorems.hex_eb.hex_46.Thm_AdaptiveRefresh_Main_RAMImplementation_placed_arith_iterate
import Theorems.hex_81.hex_08.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_rate_arithmetic
import Theorems.hex_fe.hex_cc.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_sampled_execution_bundle_03
import Theorems.hex_59.hex_6d.Thm_AdaptiveRefresh_Main_budget_sampling_work_bound
open MeasureTheory Filter Set VehicleRoutingSurvey.Routing
open scoped Classical BigOperators ENNReal Topology

theorem AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_04 : (∀ (K m n : ℕ) (G : AdaptiveRefresh.Main.Graph) (η : ℝ) (t : ℕ) (S : AdaptiveRefresh.Main.Strategy) (ω : ℕ → ℝ) (i : ℕ),
    have s := AdaptiveRefresh.Main.budgetRefreshRun K m n G η t Bool.false S ω i;
    List.Sublist s.live G ∧ s.deletions ≤ t) ∧
  (∀ {e : AdaptiveRefresh.Main.RAMImplementation.CoupledInput} {a : e.Node} {o : AdaptiveRefresh.Main.Snapshot},
      AdaptiveRefresh.Main.RAMImplementation.CoupledInput.YieldInfo a o →
        e.Valid →
          e.η ≤ 1 / 2 →
            e.Aligned a →
              ∀ (c : ℝ),
                AdaptiveRefresh.Main.ReweightedSubgraph e.n o.G o.H ∧
                  ↑(List.length o.H) ≤
                      AdaptiveRefresh.Main.sizeBudget
                        (AdaptiveRefresh.Main.RAMImplementation.sampledTransferBounds e.K c) e.n e.m e.η ∧
                    ∀ (u : Fin e.n),
                      (a.halves ↑u).length ≤
                        AdaptiveRefresh.Main.RAMImplementation.CoupledInput.sampleLimit e.K e.m e.η e.Δ c) ∧
    (∀ {e : AdaptiveRefresh.Main.RAMImplementation.CoupledInput} {f a : e.Node} {o : AdaptiveRefresh.Main.Snapshot},
        e.Valid →
          e.η ≤ 1 / 2 →
            ∀ (c : ℝ),
              e.Aligned f →
                f.s.work ≤ 10000 * (e.n + e.m + 1) * ((Max.max 2 e.m).log2 + 3) ^ 2 →
                  f.r.refreshes = 0 →
                    e.SamplerBound (AdaptiveRefresh.Main.RAMImplementation.CoupledInput.sampleLimit e.K e.m e.η e.Δ c) →
                      AdaptiveRefresh.Main.RAMImplementation.CoupledInput.RunPath f a →
                        AdaptiveRefresh.Main.RAMImplementation.CoupledInput.YieldInfo a o →
                          a.r.refreshes ≤ 3 →
                            ↑o.work ≤
                              AdaptiveRefresh.Main.initBudget
                                (AdaptiveRefresh.Main.RAMImplementation.sampledTransferBounds e.K c) e.n e.m e.η) ∧
      (∀ {e : AdaptiveRefresh.Main.RAMImplementation.CoupledInput} {f a : e.Node} {o : AdaptiveRefresh.Main.Snapshot},
          e.Valid →
            e.η ≤ 1 / 2 →
              ∀ (c : ℝ),
                e.SamplerBound (AdaptiveRefresh.Main.RAMImplementation.CoupledInput.sampleLimit e.K e.m e.η e.Δ c) →
                  ∀ {first : AdaptiveRefresh.Main.Snapshot},
                    e.Aligned f →
                      AdaptiveRefresh.Main.RAMImplementation.CoupledInput.YieldInfo f first →
                        AdaptiveRefresh.Main.RAMImplementation.CoupledInput.RunPath f a →
                          AdaptiveRefresh.Main.RAMImplementation.CoupledInput.YieldInfo a o →
                            ∀ (j : ℕ),
                              a.r.refreshes ≤ 2 * j + 3 →
                                ↑o.work - ↑first.work ≤
                                  AdaptiveRefresh.Main.updateBudget
                                    (AdaptiveRefresh.Main.RAMImplementation.sampledTransferBounds e.K c) e.m j e.η) ∧
        (∀ (K n m : ℕ) (G : AdaptiveRefresh.Main.Graph) (H : List ℕ) (halves : ℕ → List ℕ) (w : ℕ → ℝ) (η : ℝ)
            (s : VehicleRoutingSurvey.Routing.ArithmeticState),
            1 ≤ K →
              AdaptiveRefresh.Main.ValidGraph n G →
                List.length G ≤ m →
                  (∀ e ∈ G, e.weight = 1) →
                    0 < η →
                      n < List.length G →
                        AdaptiveRefresh.Main.budgetSamplingRate K m η (AdaptiveRefresh.Main.initialMaxDegree n G) ≠ 1 →
                          s.pc = 0 →
                            s.halted = Bool.false →
                              s.nr 0 = 0 →
                                s.nr 15 = Max.max 2 m →
                                  s.nr 100 = n →
                                    s.nr 108 =
                                        (AdaptiveRefresh.Main.RAMImplementation.canonicalSampledBases n m).edgeUBase →
                                      s.nr 109 =
                                          (AdaptiveRefresh.Main.RAMImplementation.canonicalSampledBases n m).edgeVBase →
                                        s.nr 111 = m →
                                          s.nr 112 = List.length G →
                                            (AdaptiveRefresh.Main.RAMImplementation.canonicalSampledBases n
                                                          m).halfEdgeIdxBase +
                                                      2 * m +
                                                    n +
                                                  1 ≤
                                                s.nr 151 →
                                              s.rr 45 = η →
                                                s.rr 20 =
                                                    (AdaptiveRefresh.Main.budgetSamplingRate K m η
                                                        (AdaptiveRefresh.Main.initialMaxDegree n G))⁻¹ →
                                                  AdaptiveRefresh.Main.RAMImplementation.SampledGraphInv
                                                      (AdaptiveRefresh.Main.RAMImplementation.canonicalSampledBases n m)
                                                      G H halves w s.nm s.rm →
                                                    (∀ (j : ℕ), m ≤ j → s.rm j = 0) →
                                                      have d := (Max.max 2 m).log2 + 1;
                                                      have stride := 2 * 2 ^ d;
                                                      have table := s.nr 151;
                                                      have leaf := table + n;
                                                      have dense := leaf + stride;
                                                      have links := dense + m;
                                                      have arena := links + stride;
                                                      have Δ := AdaptiveRefresh.Main.initialMaxDegree n G;
                                                      ∃
                                                        k ≤
                                                          6 * d + 22 + (6 * n + 10) + (7 * 2 ^ d + 5) +
                                                              (8 * List.length G + 2) +
                                                            ((24 * (d + 1) + 24) * List.length G + 3),
                                                        have t :=
                                                          (VehicleRoutingSurvey.Routing.arithmeticStep
                                                                (AdaptiveRefresh.Main.RAMImplementation.forestBuildArith
                                                                  K))^[k]
                                                            s;
                                                        t.pc = 111 ∧
                                                          t.halted = Bool.false ∧
                                                            t.nr 0 = 0 ∧
                                                              t.nr 100 = n ∧
                                                                t.nr 111 = m ∧
                                                                  t.nr 112 = List.length G ∧
                                                                    t.nr 113 = 2 ^ d ∧
                                                                      t.nr 114 = d ∧
                                                                        t.nr 117 = leaf ∧
                                                                          t.nr 118 = links ∧
                                                                            t.nr 120 = table ∧
                                                                              t.nr 121 = dense ∧
                                                                                t.nr 122 = dense ∧
                                                                                  t.nr 133 = 1 ∧
                                                                                    t.nr 134 = stride ∧
                                                                                      t.nr 151 = table ∧
                                                                                        t.nr 153 = arena ∧
                                                                                          t.nr 156 =
                                                                                              arena + n * stride ∧
                                                                                            (∀ (r : ℕ),
                                                                                                r ≠ 14 →
                                                                                                  r ≠ 16 →
                                                                                                    r ≠ 17 →
                                                                                                      r ≠ 18 →
                                                                                                        r ≠ 19 →
                                                                                                          r < 70 ∨
                                                                                                              79 < r →
                                                                                                            r ≠ 113 →
                                                                                                              r ≠ 114 →
                                                                                                                r ≠
                                                                                                                    117 →
                                                                                                                  r ≠
                                                                                                                      118 →
                                                                                                                    r ≠
                                                                                                                        120 →
                                                                                                                      r ≠
                                                                                                                          121 →
                                                                                                                        r ≠
                                                                                                                            122 →
                                                                                                                          r ≠
                                                                                                                              133 →
                                                                                                                            r ≠
                                                                                                                                134 →
                                                                                                                              r ≠
                                                                                                                                  150 →
                                                                                                                                r ≠
                                                                                                                                    153 →
                                                                                                                                  r ≠
                                                                                                                                      154 →
                                                                                                                                    r ≠
                                                                                                                                        155 →
                                                                                                                                      r ≠
                                                                                                                                          156 →
                                                                                                                                        r ≠
                                                                                                                                            157 →
                                                                                                                                          t.nr
                                                                                                                                              r =
                                                                                                                                            s.nr
                                                                                                                                              r) ∧
                                                                                              t.rr 20 =
                                                                                                  (AdaptiveRefresh.Main.budgetSamplingRate
                                                                                                      K m η Δ)⁻¹ ∧
                                                                                                t.rr 45 = η ∧
                                                                                                  t.rr 140 = 8 * Δ ∧
                                                                                                    t.rr 141 =
                                                                                                        η * Δ / 2 ∧
                                                                                                      (∀ (r : ℕ),
                                                                                                          r ≠ 60 →
                                                                                                            r ≠ 61 →
                                                                                                              r ≠ 70 →
                                                                                                                r ≠ 71 →
                                                                                                                  r ≠
                                                                                                                      140 →
                                                                                                                    r ≠
                                                                                                                        141 →
                                                                                                                      r ≠
                                                                                                                          143 →
                                                                                                                        r ≠
                                                                                                                            144 →
                                                                                                                          t.rr
                                                                                                                              r =
                                                                                                                            s.rr
                                                                                                                              r) ∧
                                                                                                        (∀ j < n,
                                                                                                            t.nm
                                                                                                                (table +
                                                                                                                  j) =
                                                                                                              AdaptiveRefresh.Main.RAMImplementation.vertexTreeBase
                                                                                                                arena d
                                                                                                                j) ∧
                                                                                                          (∀
                                                                                                              x <
                                                                                                                2 ^ d *
                                                                                                                  2,
                                                                                                              t.nm
                                                                                                                  (links +
                                                                                                                    x) =
                                                                                                                x / 2) ∧
                                                                                                            (∀
                                                                                                                j <
                                                                                                                  List.length
                                                                                                                    G,
                                                                                                                t.nm
                                                                                                                      (leaf +
                                                                                                                        (2 ^
                                                                                                                            d +
                                                                                                                          j)) =
                                                                                                                    j ∧
                                                                                                                  t.nm
                                                                                                                      (dense +
                                                                                                                        j) =
                                                                                                                    2 ^
                                                                                                                        d +
                                                                                                                      j) ∧
                                                                                                              AdaptiveRefresh.Main.RAMImplementation.IncidentForestInv
                                                                                                                  n
                                                                                                                  arena
                                                                                                                  d
                                                                                                                  (AdaptiveRefresh.Main.RAMImplementation.incidentForestMask
                                                                                                                    G d
                                                                                                                    fun
                                                                                                                      j =>
                                                                                                                    Decidable.decide
                                                                                                                      (j <
                                                                                                                        List.length
                                                                                                                          G))
                                                                                                                  t.nm
                                                                                                                  t.rm ∧
                                                                                                                (∀
                                                                                                                    (j :
                                                                                                                      ℕ),
                                                                                                                    j <
                                                                                                                          table ∨
                                                                                                                        arena +
                                                                                                                            n *
                                                                                                                              stride ≤
                                                                                                                          j →
                                                                                                                      t.nm
                                                                                                                          j =
                                                                                                                        s.nm
                                                                                                                          j) ∧
                                                                                                                  ∀
                                                                                                                    (j :
                                                                                                                      ℕ),
                                                                                                                    j <
                                                                                                                          arena ∨
                                                                                                                        arena +
                                                                                                                            n *
                                                                                                                              stride ≤
                                                                                                                          j →
                                                                                                                      t.rm
                                                                                                                          j =
                                                                                                                        s.rm
                                                                                                                          j) ∧
          (∀ (steps : ℕ) (s : VehicleRoutingSurvey.Routing.ArithmeticState),
              s.pc ≤ 93 →
                s.halted = Bool.false →
                  ((VehicleRoutingSurvey.Routing.arithmeticStep
                              AdaptiveRefresh.Main.RAMImplementation.removeIncidentKernel)^[steps]
                          s).halted =
                      Bool.true →
                    ∃ k < steps,
                      have a :=
                        (VehicleRoutingSurvey.Routing.arithmeticStep
                              AdaptiveRefresh.Main.RAMImplementation.removeIncidentLoopCode)^[k]
                          s;
                      have s' :=
                        (VehicleRoutingSurvey.Routing.arithmeticStep
                              AdaptiveRefresh.Main.RAMImplementation.removeIncidentKernel)^[steps]
                          s;
                      a.pc = 93 ∧ a.halted = Bool.false ∧ a.nr = s'.nr ∧ a.rr = s'.rr ∧ a.nm = s'.nm ∧ a.rm = s'.rm) ∧
            ∀ {n : ℕ} (z : AdaptiveRefresh.Main.RefreshState n) (η Δ : ℝ)
              (s : VehicleRoutingSurvey.Routing.ArithmeticState) (u v : Fin n),
              (∀ (j : Fin n), z.estimated j ≤ z.estimated u) →
                (∀ (j : Fin n), z.estimated j = z.estimated u → u ≤ j) →
                  (∀ (j : Fin n),
                      AdaptiveRefresh.Main.RAMImplementation.degreeViolationScore z η Δ j ≤
                        AdaptiveRefresh.Main.RAMImplementation.degreeViolationScore z η Δ v) →
                    (∀ (j : Fin n),
                        AdaptiveRefresh.Main.RAMImplementation.degreeViolationScore z η Δ j =
                            AdaptiveRefresh.Main.RAMImplementation.degreeViolationScore z η Δ v →
                          v ≤ j) →
                      s.pc = 0 →
                        s.halted = Bool.false →
                          s.rr 140 = 8 * Δ →
                            s.rm (s.nr 140) = z.estimated u →
                              s.nm (s.nr 140) = ↑u →
                                s.rm (s.nr 141) = AdaptiveRefresh.Main.RAMImplementation.degreeViolationScore z η Δ v →
                                  s.nm (s.nr 141) = ↑v →
                                    ∃ k ≤ 7,
                                      have a :=
                                        (VehicleRoutingSurvey.Routing.arithmeticStep
                                              AdaptiveRefresh.Main.RAMImplementation.repairChoiceCode)^[k]
                                          s;
                                      a.halted = Bool.false ∧
                                        a.nm = s.nm ∧
                                          a.rm = s.rm ∧
                                            (∀ (i : ℕ), i ≠ 10 → a.nr i = s.nr i) ∧
                                              (∀ (i : ℕ), i ≠ 80 → i ≠ 81 → a.rr i = s.rr i) ∧
                                                match AdaptiveRefresh.Main.counterChoice Δ Bool.false z with
                                                | Option.some w => a.pc = 9 ∧ a.nr 10 = ↑w
                                                | Option.none =>
                                                  match AdaptiveRefresh.Main.degreeChoice η Δ z with
                                                  | Option.some w => a.pc = 10 ∧ a.nr 10 = ↑w
                                                  | Option.none => a.pc = 11 := by sorry
