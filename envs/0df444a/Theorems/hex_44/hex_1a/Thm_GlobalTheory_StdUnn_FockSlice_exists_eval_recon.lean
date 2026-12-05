-- Prove2me | Theorems.hex_44.hex_1a.Thm_GlobalTheory_StdUnn_FockSlice_exists_eval_recon
-- name    : GlobalTheory.StdUnn.FockSlice.exists_eval_recon
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T20:50:17.478722+00:00
-- url     : https://prove2.me/theorems/441acbaf-9157-5e7b-8314-fdd024332d8f
-- title:
--   Fock Slice: exists eval recon
-- statement:
--   The Fock Slice construction uses the exists eval recon property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MemFockSpaceOfPolynomialGaussianSlices.lean#L27-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MemFockSpaceOfPolynomialGaussianSlices.lean#L27-L59

import Mathlib
import Definitions.hex_c3.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HalfData
import Definitions.hex_96.hex_4e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelWeilUnitaryConvergent_6cdf70ad939a5ece
import Definitions.hex_53.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsUniqueAdelicMatrixRealComponentsFinitePartStatement
import Definitions.hex_69.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemFockSpaceOfPolynomialGaussianSlices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ComplexConjugate TensorProduct ContDiff
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.Core.Rk.SWLaw GlobalTheory.Core.Rk.SW GlobalTheory.StdUnn
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (RealMat IsFockVec)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (swSec sZero)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.StdUnn GlobalTheory.StdUnn.FockSlice

theorem GlobalTheory.StdUnn.FockSlice.exists_eval_recon {Y : Type} (W : Submodule ℂ (Y → ℂ)) [FiniteDimensional ℂ W] :
    ∃ (S : Finset Y) (g' : Y → Y → ℂ), (∀ y, g' y ∈ W) ∧ ∀ g ∈ W, g = ∑ y ∈ S, g y • g' y := by sorry
