-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil.UnitScale.map_eq_of_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:55:16.089821+00:00
-- url     : https://prove2.me/submissions/3d6af5e3-cc74-4d7f-8292-5f0873deadf4

import Mathlib
import Definitions.hex_a7.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OfE
import Definitions.hex_57.hex_7b.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_FactorConjugationCancel
import Definitions.hex_1d.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalHaarScalingTensorUnits
import Theorems.hex_99.hex_60.Thm_GlobalTheory_CompanionTheory_SW_Flow_map_eq_of_conj
import Theorems.hex_8b.hex_6c.Thm_GlobalTheory_CompanionTheory_SW_HaarInv_map_eq_of_conj
import Theorems.hex_c3.hex_dc.Thm_GlobalTheory_CompanionTheory_SW_RmulPF_map_eq_of_conj
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_ed.hex_f2.Thm_GroundTheory_Automorphic_IsCongr_map
import Theorems.hex_e0.hex_84.Thm_GroundTheory_Automorphic_IsHermitianFor_map
import Theorems.hex_0c.hex_1c.Thm_GroundTheory_Automorphic_SqNorm_map
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_34.hex_b1.Thm_UpperTheory_Reformulated_B_FactorConjugationCancel_map_eq_of_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology Filter PositivityTheory.Rg.Base1 GroundTheory.Global GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil
open scoped TensorProduct ENNReal NNReal Matrix Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil.UnitScale
open GlobalTheory.CompanionTheory.SW.WBox (cK eW)
namespace GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil.UnitScale
theorem _root_.solution {G : Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (m s : G ≃ₜ+ G) (ν : Measure G) [ν.IsAddHaarMeasure] (c : ℝ≥0) (hs : ∀ x, s (s x) = x)
    (h : ν.map (fun x => s (m (s (m x)))) = (c * c) • ν) : ν.map m = c • ν :=
  _root_.UpperTheory.Reformulated.B.FactorConjugationCancel.map_eq_of_conj m s ν c hs h
end GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil.UnitScale
