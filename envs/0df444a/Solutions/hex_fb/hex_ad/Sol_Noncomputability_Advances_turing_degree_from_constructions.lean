-- Prove2me | solution 1 for Noncomputability.Advances.turing_degree_from_constructions
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-14T07:18:19.329109+00:00
-- url     : https://prove2.me/submissions/4f7e3bc2-2a8e-4fbf-b067-2b06689b6eeb

import Definitions.hex_89.hex_ac.Def_NCCode05
import Definitions.hex_66.hex_80.Def_NCInterfaces
import Definitions.hex_e2.hex_6b.Def_NCModel

/- Advances.Oracle.Assembly -/
section
/-! # Both Turing reductions and the degree of the strict cuts -/
namespace Noncomputability.Advances

theorem turing_degree_from_constructions
    (tests : HardTests) (entropy : EntropyConstruction) (share : SharingConstruction)
    (δ ε : ℚ) (hd : 0 < δ) (_he : 0 < ε) :
    HaltingApproximates Channel.Q ∧ HaltingApproximates Channel.P ∧
    HaltingApproximates Channel.C ∧ HaltingApproximates Channel.hInf ∧
    EstimatesDecideHalting Channel.Q (CloseRates δ) ε ∧
    EstimatesDecideHalting Channel.P (CloseRates δ) ε ∧
    EstimatesDecideHalting Channel.C (CloseRates δ) ε ∧
    EstimatesDecideHalting Channel.hInf AllChannels ε := by
  obtain ⟨q,p,c,h⟩ := upper_degree
  exact ⟨q,p,c,h,
    capacity_decides tests entropy share δ ε hd Channel.Q quantum_interval,
    capacity_decides tests entropy share δ ε hd Channel.P private_interval,
    capacity_decides tests entropy share δ ε hd Channel.C classical_interval,
    entropy_decides tests entropy ε⟩

theorem threshold_degree_from_constructions
    (tests : HardTests) (entropy : EntropyConstruction) (share : SharingConstruction)
    (δ : ℚ) (hd : 0 < δ) :
    CutDegree (fun T r => r < T.Q) (CloseRates δ) ∧
    CutDegree (fun T r => r < T.P) (CloseRates δ) ∧
    CutDegree (fun T r => r < T.C) (CloseRates δ) ∧
    CutDegree (fun T r => T.hInf < r) AllChannels :=
  ⟨capacity_threshold quantum_cut (capacity_margin tests entropy share δ hd _ quantum_interval 0),
   capacity_threshold private_cut (capacity_margin tests entropy share δ hd _ private_interval 0),
   capacity_threshold classical_cut (capacity_margin tests entropy share δ hd _ classical_interval 0),
   entropy_threshold entropy_cut (entropy_margin tests entropy 0)⟩

end Noncomputability.Advances
end

open Noncomputability Noncomputability.Advances

theorem solution : ∀ (tests : HardTests) (entropy : EntropyConstruction) (share : SharingConstruction)
    (δ ε : ℚ) (hd : 0 < δ) (he : 0 < ε),
    HaltingApproximates Channel.Q ∧ HaltingApproximates Channel.P ∧
    HaltingApproximates Channel.C ∧ HaltingApproximates Channel.hInf ∧
    EstimatesDecideHalting Channel.Q (CloseRates δ) ε ∧
    EstimatesDecideHalting Channel.P (CloseRates δ) ε ∧
    EstimatesDecideHalting Channel.C (CloseRates δ) ε ∧
    EstimatesDecideHalting Channel.hInf AllChannels ε :=
  @Noncomputability.Advances.turing_degree_from_constructions
