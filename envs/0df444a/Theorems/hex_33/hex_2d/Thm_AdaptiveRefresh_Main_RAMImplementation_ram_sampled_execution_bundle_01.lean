-- Prove2me | Theorems.hex_33.hex_2d.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_sampled_execution_bundle_01
-- name    : AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_01
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-11T23:06:13.949968+00:00
-- url     : https://prove2.me/theorems/332da3f2-14df-57aa-9149-3acd396527d3
-- title:
--   Sampled-edge updates and repair alignment
-- statement:
--   The RAM can insert a sampled edge and process an online deletion. Its traced repair can be aligned with the reference repair.

import Definitions.hex_0f.hex_e9.Def_AdaptiveRefresh_Main_RAMRepairLayout
import Theorems.hex_d1.hex_c5.Thm_AdaptiveRefresh_Main_RAMImplementation_OnlinePlacement_iterate_of_running
import Theorems.hex_a7.hex_a7.Thm_AdaptiveRefresh_Main_RAMImplementation_halfLinkKernel_correct
import Theorems.hex_3c.hex_aa.Thm_AdaptiveRefresh_Main_RAMImplementation_insertDegLinkCode_correct
import Theorems.hex_2d.hex_57.Thm_AdaptiveRefresh_Main_RAMImplementation_insertLoadCode_correct
import Theorems.hex_46.hex_d8.Thm_AdaptiveRefresh_Main_RAMImplementation_insertWriteOutCode_correct
import Theorems.hex_eb.hex_46.Thm_AdaptiveRefresh_Main_RAMImplementation_placed_arith_iterate
import Theorems.hex_f2.hex_77.Thm_AdaptiveRefresh_Main_RAMImplementation_placed_online_iterate
open MeasureTheory Filter Set VehicleRoutingSurvey.Routing
open scoped Classical BigOperators ENNReal Topology

theorem AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_01 : (∀ {e : AdaptiveRefresh.Main.RAMImplementation.CoupledInput},
    e.Valid →
      ∀ (a : e.Node),
        e.Aligned a →
          (e.actual e.horizon).stopped = Bool.true →
            ∀ (src model : AdaptiveRefresh.Main.RefreshState e.n) (u : Fin e.n) (flag : Bool) (clock steps : ℕ)
              (start finish : AdaptiveRefresh.Main.InteractionState) (new rem added : List ℕ) (halves' : ℕ → List ℕ)
              (w' : ℕ → ℝ) (est' : Fin e.n → ℝ),
              e.run clock = start →
                AdaptiveRefresh.Main.RAMImplementation.HeaderMatches model src →
                  e.actual (a.index + 1) = AdaptiveRefresh.Main.contract u flag Bool.false (e.raw a.index) src →
                    src.stopped = Bool.false →
                      src.refreshes = a.r.refreshes →
                        List.Sublist model.live e.G →
                          a.model.H = model.H →
                            AdaptiveRefresh.Main.RAMImplementation.SampledGraphInv
                                (AdaptiveRefresh.Main.RAMImplementation.canonicalSampledBases e.n e.m) e.G new halves'
                                w' finish.machine.nm finish.machine.rm →
                              (∀ j ∈ new, w' j = e.p⁻¹) →
                                new.Perm (rem ++ added) →
                                  rem.Perm
                                      (List.filter
                                        (fun j =>
                                          have edge := List.getD e.G j { id := 0, u := 0, v := 0, weight := 0 };
                                          Decidable.decide (edge.u ≠ ↑u ∧ edge.v ≠ ↑u))
                                        a.H) →
                                    have len := List.length (AdaptiveRefresh.Main.incident model.live ↑u);
                                    have selected :=
                                      AdaptiveRefresh.Main.RAMImplementation.gapSelect e.q e.ram (a.draws + 1) 0 len;
                                    have stop := a.index + 1 + len;
                                    AdaptiveRefresh.Main.RAMImplementation.RepairDrawTrace e.step start steps a.draws
                                        e.q e.ram len →
                                      List.map (fun j => List.getD e.G j { id := 0, u := 0, v := 0, weight := 0 })
                                            added =
                                          List.map
                                            (fun j =>
                                              List.getD (AdaptiveRefresh.Main.incident model.live ↑u) j
                                                { id := 0, u := 0, v := 0, weight := 0 })
                                            selected →
                                        est' =
                                            (AdaptiveRefresh.Main.contract u flag Bool.false (e.ram a.draws)
                                                model).estimated →
                                          AdaptiveRefresh.Main.RAMImplementation.HeaderMatches
                                              { live := model.live, transient := model.transient,
                                                H := AdaptiveRefresh.Main.readOutput finish.machine,
                                                pending := model.pending, estimated := est',
                                                trueCounter := model.trueCounter, variance := model.variance,
                                                refreshes := model.refreshes, counterRepairs := model.counterRepairs,
                                                deletions := model.deletions, stopped := model.stopped,
                                                history := model.history }
                                              (e.actual stop) ∧
                                            (e.actual stop).stopped = Bool.false ∧
                                              (e.actual stop).pending = [] ∧
                                                (e.actual stop).refreshes = a.r.refreshes + 1 ∧
                                                  e.cur
                                                      (a.draws + 1 +
                                                        AdaptiveRefresh.Main.RAMImplementation.GuardedGapCollector.draws
                                                          e.q e.ram (a.draws + 1) len) =
                                                    stop) ∧
  (∀ (tail : AdaptiveRefresh.Main.OnlineProgram) (n m T : ℕ) (η : ℝ) (G : AdaptiveRefresh.Main.Graph)
      (S : AdaptiveRefresh.Main.Strategy) (ω : ℕ → ℝ) (s : AdaptiveRefresh.Main.InteractionState)
      (id idx u v bu bv lu lv du dv : ℕ) (pu pv : List ℕ) (au av : ℕ → Bool),
      s.machine.pc = 0 →
        s.machine.halted = Bool.false →
          s.done = Bool.false →
            s.machine.nr 0 = 0 →
              s.message = ([1, id], []) →
                s.machine.nm (s.machine.nr 119 + id) = idx + 1 →
                  s.machine.nm (s.machine.nr 108 + idx) = u →
                    s.machine.nm (s.machine.nr 109 + idx) = v →
                      s.machine.nm (s.machine.nr 120 + u) = bu →
                        s.machine.nm (s.machine.nr 120 + v) = bv →
                          s.machine.nm (s.machine.nr 121 + idx) = lu →
                            s.machine.nm (s.machine.nr 122 + idx) = lv →
                              pu ≠ [] →
                                pv ≠ [] →
                                  pu.Nodup →
                                    pv.Nodup →
                                      AdaptiveRefresh.Main.RAMImplementation.RankParentChain s.machine.nm bu lu pu →
                                        AdaptiveRefresh.Main.RAMImplementation.RankParentChain s.machine.nm bv lv pv →
                                          (∀ x ∈ pu, s.machine.nm (bu + x) = x / 2) →
                                            (∀ x ∈ pv, s.machine.nm (bv + x) = x / 2) →
                                              AdaptiveRefresh.Main.RAMImplementation.ValidActiveTree s.machine.rm bu au
                                                  du 1 →
                                                AdaptiveRefresh.Main.RAMImplementation.ValidActiveTree s.machine.rm bv
                                                    av dv 1 →
                                                  AdaptiveRefresh.Main.RAMImplementation.MarksActiveAncestors au lu pu
                                                      du 1 →
                                                    AdaptiveRefresh.Main.RAMImplementation.MarksActiveAncestors av lv pv
                                                        dv 1 →
                                                      (∀ x < 2 ^ du * 2, ∀ y ∈ pv, bu + x ≠ bv + y) →
                                                        (∀ x < 2 ^ dv * 2, ∀ y ∈ pu, bv + x ≠ bu + y) →
                                                          have k := 6 * (pu.length + pv.length) + 22;
                                                          have t :=
                                                            (AdaptiveRefresh.Main.onlineStep
                                                                  (AdaptiveRefresh.Main.RAMImplementation.onlineDeletion
                                                                    tail)
                                                                  n m 0 T η G Bool.true S ω)^[k]
                                                              s;
                                                          k ≤ 6 * (lu.log2 + lv.log2 + 2) + 22 ∧
                                                            t.machine.pc = 34 ∧
                                                              t.machine.halted = Bool.false ∧
                                                                t.done = Bool.false ∧
                                                                  t.machine.nm = s.machine.nm ∧
                                                                    t.work = s.work + k ∧
                                                                      t.history = s.history ∧
                                                                        t.G = s.G ∧
                                                                          t.message = s.message ∧
                                                                            t.outputs = s.outputs ∧
                                                                              AdaptiveRefresh.Main.RAMImplementation.ValidActiveTree
                                                                                  t.machine.rm bu
                                                                                  (Function.update au lu Bool.false) du
                                                                                  1 ∧
                                                                                AdaptiveRefresh.Main.RAMImplementation.ValidActiveTree
                                                                                    t.machine.rm bv
                                                                                    (Function.update av lv Bool.false)
                                                                                    dv 1 ∧
                                                                                  (∀ (addr : ℕ),
                                                                                      (∀ x ∈ pu, addr ≠ bu + x) →
                                                                                        (∀ x ∈ pv, addr ≠ bv + x) →
                                                                                          t.machine.rm addr =
                                                                                            s.machine.rm addr) ∧
                                                                                    t.machine.nr 0 = 0 ∧
                                                                                      t.machine.nr 10 = u ∧
                                                                                        t.machine.nr 11 = v ∧
                                                                                          (∀ (r : ℕ),
                                                                                              100 ≤ r →
                                                                                                t.machine.nr r =
                                                                                                  s.machine.nr r) ∧
                                                                                            ∀ (r : ℕ),
                                                                                              r ≠ 70 →
                                                                                                r ≠ 71 →
                                                                                                  t.machine.rr r =
                                                                                                    s.machine.rr r) ∧
    ∀ (b : AdaptiveRefresh.Main.RAMImplementation.SampledBases),
      AdaptiveRefresh.Main.RAMImplementation.DisjointSampledBases b →
        ∀ (G : AdaptiveRefresh.Main.Graph) (H : List ℕ) (halves : ℕ → List ℕ) (w : ℕ → ℝ)
          (s : VehicleRoutingSurvey.Routing.ArithmeticState) (idx : ℕ) (wNew : ℝ),
          AdaptiveRefresh.Main.RAMImplementation.SampledGraphInv b G H halves w s.nm s.rm →
            AdaptiveRefresh.Main.RAMImplementation.SampledBaseRegs b s.nr →
              ∀ (hidx : idx < List.length G),
                idx ∉ H →
                  s.pc = 0 →
                    s.halted = Bool.false →
                      s.nr 0 = 0 →
                        s.nr 20 = idx →
                          s.rr 20 = wNew →
                            ∃ steps ≤ 65,
                              have a :=
                                (VehicleRoutingSurvey.Routing.arithmeticStep
                                      AdaptiveRefresh.Main.RAMImplementation.sampledInsertKernel)^[steps]
                                  s;
                              have e := G[idx];
                              have halves' :=
                                Function.update (Function.update halves e.u ((2 * idx + 1) :: halves e.u)) e.v
                                  ((2 * idx + 2) :: halves e.v);
                              a.pc = 65 ∧
                                a.halted = Bool.false ∧
                                  (∀ r < 20, a.nr r = s.nr r) ∧
                                    (∀ (r : ℕ), 40 ≤ r → r < 90 → a.nr r = s.nr r) ∧
                                      (∀ (r : ℕ), 100 ≤ r → a.nr r = s.nr r) ∧
                                        a.rr = s.rr ∧
                                          (∀ (addr : ℕ), b.edgeIdBase ≤ addr → a.nm addr = s.nm addr) ∧
                                            (∀ (addr : ℕ), b.m ≤ addr → a.rm addr = s.rm addr) ∧
                                              AdaptiveRefresh.Main.RAMImplementation.SampledGraphInv b G (H ++ [idx])
                                                halves' (Function.update w idx wNew) a.nm a.rm := by sorry
