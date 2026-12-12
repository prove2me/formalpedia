-- Prove2me | Theorems.hex_34.hex_f3.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_sampled_execution_bundle_07
-- name    : AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_07
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-12T00:00:00.691005+00:00
-- url     : https://prove2.me/theorems/34f3366e-4e5d-5a62-8874-297d271ab018
-- title:
--   Correctness of the complete sampled repair
-- statement:
--   The sampled repair routine implements the reference repair, maintains the loop invariant, and exposes its edge updates and random draws.

import Definitions.hex_0f.hex_e9.Def_AdaptiveRefresh_Main_RAMRepairLayout
open MeasureTheory Filter Set VehicleRoutingSurvey.Routing
open scoped Classical BigOperators ENNReal Topology

theorem AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_07 : ∀ (K n m T : ℕ) (η : ℝ) (G : AdaptiveRefresh.Main.Graph) (S : AdaptiveRefresh.Main.Strategy) (ω : ℕ → ℝ)
  (s : AdaptiveRefresh.Main.InteractionState) (H : List ℕ) (halves : ℕ → List ℕ) (w : ℕ → ℝ) (liveBool : ℕ → Bool)
  (ref : AdaptiveRefresh.Main.RefreshState n) (u : Fin n) (score : Fin n → ℝ),
  1 ≤ K →
    AdaptiveRefresh.Main.ValidGraph n G →
      List.length G ≤ m →
        (∀ e ∈ G, e.weight = 1) →
          0 < η →
            n < List.length G →
              AdaptiveRefresh.Main.budgetSamplingRate K m η (AdaptiveRefresh.Main.initialMaxDegree n G) ≠ 1 →
                (∀ (i : ℕ), ω i ∈ Set.Ico 0 1) →
                  s.machine.pc = 544 →
                    s.machine.nr 10 = ↑u →
                      AdaptiveRefresh.Main.RAMImplementation.SampledLoopCore K n m T η G
                          {
                            machine :=
                              have __src := s.machine;
                              { pc := 532, nr := __src.nr, rr := __src.rr, nm := __src.nm, rm := __src.rm,
                                halted := __src.halted },
                            G := s.G, message := s.message, history := s.history, outputs := s.outputs, work := s.work,
                            done := s.done }
                          H halves w liveBool ref →
                        AdaptiveRefresh.Main.RAMImplementation.MaxHeapInv n (2 ^ ((Max.max 2 m).log2 + 1))
                            (s.machine.nr 136) score s.machine.nm s.machine.rm →
                          (∀ (v : Fin n),
                              v ≠ u →
                                (∀ x ∈ halves ↑u,
                                    have idx :=
                                      s.machine.nm
                                        ((AdaptiveRefresh.Main.RAMImplementation.canonicalSampledBases n
                                              m).halfEdgeIdxBase +
                                          x);
                                    (List.getD G idx { id := 0, u := 0, v := 0, weight := 0 }).u ≠ ↑v ∧
                                      (List.getD G idx { id := 0, u := 0, v := 0, weight := 0 }).v ≠ ↑v) →
                                  score v =
                                    if
                                        η * AdaptiveRefresh.Main.initialMaxDegree n G / 2 <
                                          |AdaptiveRefresh.Main.degree n ref.H v -
                                              AdaptiveRefresh.Main.degree n ref.live v| then
                                      1
                                    else 0) →
                            have d := (Max.max 2 m).log2 + 1;
                            have p :=
                              AdaptiveRefresh.Main.budgetSamplingRate K m η (AdaptiveRefresh.Main.initialMaxDegree n G);
                            have len := List.length (AdaptiveRefresh.Main.incident ref.live ↑u);
                            have drawCtr := ω s.history.2.2.length;
                            have drawsGap :=
                              AdaptiveRefresh.Main.RAMImplementation.GuardedGapCollector.draws (1 - p) ω
                                (s.history.2.2.length + 1) len;
                            have selected :=
                              AdaptiveRefresh.Main.RAMImplementation.gapSelect (1 - p) ω (s.history.2.2.length + 1) 0
                                len;
                            have stepDeg := (d + 1) * (5 * d + 10) + 15 * (d + 1) + 32;
                            have workBound :=
                              1 + (30 * (d + 1) + 9 * d + 52) + (6 * (halves ↑u).length + (d + 1) * (5 * d + 10) + 25) +
                                        3 +
                                      (5 + 93 * (halves ↑u).length + 5 +
                                              (19 + 18 * (m.log2 + 1)) * (selected.length + 1) +
                                            5 +
                                          (1 + selected.length * (87 + 9 * d + (d + 1) * (5 * d + 10))) +
                                        1) +
                                    1 +
                                  (stepDeg + (2 * stepDeg + 10) * ((halves ↑u).length + selected.length) + 6) +
                                1;
                            ∃ k ≤ workBound,
                              AdaptiveRefresh.Main.RAMImplementation.RepairDrawTrace
                                  (AdaptiveRefresh.Main.onlineStep
                                    (AdaptiveRefresh.Main.RAMImplementation.sampledRefreshProgram K) n m 0 T η G
                                    Bool.true S ω)
                                  s k s.history.2.2.length (1 - p) ω len ∧
                                ∃ H' halves' w' est' H_rem selectedEdges,
                                  have t :=
                                    (AdaptiveRefresh.Main.onlineStep
                                          (AdaptiveRefresh.Main.RAMImplementation.sampledRefreshProgram K) n m 0 T η G
                                          Bool.true S ω)^[k]
                                      s;
                                  have ref' :=
                                    { live := ref.live, transient := ref.transient,
                                      H := AdaptiveRefresh.Main.readOutput t.machine, pending := ref.pending,
                                      estimated := est', trueCounter := ref.trueCounter, variance := ref.variance,
                                      refreshes := ref.refreshes, counterRepairs := ref.counterRepairs,
                                      deletions := ref.deletions, stopped := ref.stopped, history := ref.history };
                                  AdaptiveRefresh.Main.RAMImplementation.SampledLoopInv K n m T η G t H' halves' w'
                                      liveBool ref' ∧
                                    t.work = s.work + k ∧
                                      t.history.1 = s.history.1 ∧
                                        t.history.2.1 = s.history.2.1 ∧
                                          t.history.2.2.length = s.history.2.2.length + (1 + drawsGap) ∧
                                            t.outputs = s.outputs ∧
                                              t.message = s.message ∧
                                                H'.Perm (H_rem ++ selectedEdges) ∧
                                                  H_rem.Perm
                                                      (List.filter
                                                        (fun idx =>
                                                          have e :=
                                                            List.getD G idx { id := 0, u := 0, v := 0, weight := 0 };
                                                          Decidable.decide (e.u ≠ ↑u ∧ e.v ≠ ↑u))
                                                        H) ∧
                                                    selectedEdges.length = selected.length ∧
                                                      List.map
                                                            (fun i =>
                                                              List.getD G i { id := 0, u := 0, v := 0, weight := 0 })
                                                            selectedEdges =
                                                          List.map
                                                            (fun r =>
                                                              List.getD (AdaptiveRefresh.Main.incident ref.live ↑u) r
                                                                { id := 0, u := 0, v := 0, weight := 0 })
                                                            selected ∧
                                                        (∀ idx ∈ selectedEdges,
                                                            idx < List.length G ∧
                                                              liveBool idx = Bool.true ∧
                                                                have e :=
                                                                  List.getD G idx
                                                                    { id := 0, u := 0, v := 0, weight := 0 };
                                                                e.u = ↑u ∨ e.v = ↑u) ∧
                                                          est' =
                                                            (AdaptiveRefresh.Main.contract u Bool.true Bool.false
                                                                drawCtr ref).estimated := by sorry
