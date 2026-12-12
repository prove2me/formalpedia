-- Prove2me | Theorems.hex_3b.hex_8e.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_sampled_edge_deletion
-- name    : AdaptiveRefresh.Main.RAMImplementation.ram_sampled_edge_deletion
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-12T00:03:58.887621+00:00
-- url     : https://prove2.me/theorems/3b8e099c-0f5c-52df-9571-d2ac1ae706c3
-- title:
--   Single sampled-edge deletion
-- statement:
--   The RAM removes the designated sampled edge while preserving the packed storage and the incident lists of the remaining graph.

import Definitions.hex_0f.hex_e9.Def_AdaptiveRefresh_Main_RAMRepairLayout
open MeasureTheory Filter Set VehicleRoutingSurvey.Routing
open scoped Classical BigOperators ENNReal Topology

theorem AdaptiveRefresh.Main.RAMImplementation.ram_sampled_edge_deletion : ∀ (b : AdaptiveRefresh.Main.RAMImplementation.SampledBases),
  AdaptiveRefresh.Main.RAMImplementation.DisjointSampledBases b →
    ∀ (G : AdaptiveRefresh.Main.Graph) (H : List ℕ) (halves : ℕ → List ℕ) (w : ℕ → ℝ)
      (s : VehicleRoutingSurvey.Routing.ArithmeticState) (idx : ℕ),
      AdaptiveRefresh.Main.RAMImplementation.SampledGraphInv b G H halves w s.nm s.rm →
        AdaptiveRefresh.Main.RAMImplementation.SampledBaseRegs b s.nr →
          ∀ (hidx : idx < List.length G),
            idx ∈ H →
              s.pc = 0 →
                s.halted = Bool.false →
                  s.nr 0 = 0 →
                    s.nr 20 = idx →
                      ∃ steps ≤ 85,
                        ∃ hole,
                          ∃ (hhole : hole < H.length),
                            H[hole] = idx ∧
                              have a :=
                                (VehicleRoutingSurvey.Routing.arithmeticStep
                                      AdaptiveRefresh.Main.RAMImplementation.sampledDeleteKernel)^[steps]
                                  s;
                              have e := G[idx];
                              have halves' :=
                                Function.update (Function.update halves e.u ((halves e.u).erase (2 * idx + 1))) e.v
                                  ((halves e.v).erase (2 * idx + 2));
                              a.pc = 85 ∧
                                a.halted = Bool.false ∧
                                  (∀ r < 20, a.nr r = s.nr r) ∧
                                    (∀ (r : ℕ), 40 ≤ r → r < 90 → a.nr r = s.nr r) ∧
                                      (∀ (r : ℕ), 100 ≤ r → a.nr r = s.nr r) ∧
                                        (∀ r < 21, a.rr r = s.rr r) ∧
                                          (∀ (r : ℕ), 22 ≤ r → a.rr r = s.rr r) ∧
                                            (∀ (addr : ℕ), b.edgeIdBase ≤ addr → a.nm addr = s.nm addr) ∧
                                              (∀ (addr : ℕ), b.m ≤ addr → a.rm addr = s.rm addr) ∧
                                                AdaptiveRefresh.Main.RAMImplementation.SampledGraphInv b G
                                                  (AdaptiveRefresh.Main.RAMImplementation.swapPopAt H hole) halves' w
                                                  a.nm a.rm := by sorry
