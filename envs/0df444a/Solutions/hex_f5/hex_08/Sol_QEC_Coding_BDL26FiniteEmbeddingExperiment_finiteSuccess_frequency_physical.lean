-- Prove2me | solution 1 for QEC.Coding.BDL26FiniteEmbeddingExperiment.finiteSuccess_frequency_physical
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-12T01:09:54.266874+00:00
-- url     : https://prove2.me/submissions/527867c2-bba9-4910-ae61-1a12a02609ea

import Definitions.hex_3b.hex_2a.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_FiniteExperiment
import Definitions.hex_99.hex_be.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_FiniteExperimentGeometry
import Theorems.hex_71.hex_c9.Thm_QEC_Coding_BDL26RandomPhysicalLocality_frequency_physical
import Theorems.hex_aa.hex_40.Thm_QEC_Coding_CSSGibbs_hamiltonian_symmetric


set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26FiniteEmbeddingExperiment
open Classical MeasureTheory ProbabilityTheory
open BDL26FiniteTannerSquare BDL26DecodingGraph BDL26ReplacementEmbedding
open BDL26RandomPerturbation BDL26RandomPhysicalLocality BDL26CSSHamiltonian
open Semantics Semantics.Davies
open QEC.Coding.ProbabilisticConstruction.SphericalCap
open QEC.Coding.ProbabilisticConstruction.Resampling
namespace QEC.Coding.BDL26FiniteEmbeddingExperiment
theorem _root_.solution {L : ℝ} (p : GeometricParameters L) (n : ℕ)
    {z : Experiment p n} (hz : z ∈ finiteSuccess p n) (i : Fin (n+1))
    (q : Physical (perturbationOddScale p) i.val) (a : CSSDaviesLocality.Axis) (ω : ℝ) :
    (BDL26CSSDaviesLocality.subsystem (perturbationOddScale p) i.val q).OperatorSupportedOnRegister
      (actualFrequency (hamiltonian (perturbationOddScale p) i.val)
        (BDL26CSSDaviesLocality.hamiltonian_symmetric (perturbationOddScale p) i.val)
        (BDL26CSSDaviesLocality.coupling (perturbationOddScale p) i.val q a) ω) ∧
    (∀ r ∈ region (perturbationOddScale p) i.val q,
      dist (history p n z i (.q r)) (history p n z i (.q q)) ≤ 2) ∧
    (∀ r ∈ region (perturbationOddScale p) i.val q,
      ∀ s ∈ region (perturbationOddScale p) i.val q,
      dist (history p n z i (.q r)) (history p n z i (.q s)) ≤ 4) ∧
    (BDL26CSSDaviesLocality.subsystem (perturbationOddScale p) i.val q).selected.card ≤ 50 :=
  frequency_physical _ _ _ (hz.2.2 i) q a ω
end QEC.Coding.BDL26FiniteEmbeddingExperiment
