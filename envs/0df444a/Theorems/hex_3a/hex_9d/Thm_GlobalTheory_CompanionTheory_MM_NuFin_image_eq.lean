-- Prove2me | Theorems.hex_3a.hex_9d.Thm_GlobalTheory_CompanionTheory_MM_NuFin_image_eq
-- name    : GlobalTheory.CompanionTheory.MM.NuFin.image_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T17:37:33.09288+00:00
-- url     : https://prove2.me/theorems/3a9d41a3-f84d-5ed0-aea6-9093adcce535
-- title:
--   Nu Fin: image eq
-- statement:
--   The Nu Fin construction uses the image eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalHaarGLImageScaling.lean#L16-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalHaarGLImageScaling.lean#L16-L51

import Mathlib
import Definitions.hex_54.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdjOne
import Definitions.hex_71.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatAtIsCO
import Definitions.hex_dd.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalHaarGLImageScaling
import Theorems.hex_6a.hex_b4.Thm_Formalism_DivisionValues_DivisorInequalityBounds_image_eq
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC GlobalTheory.CompanionTheory.IwaAd PositivityTheory.PfSWUS GlobalTheory.CompanionTheory.SiegelND GlobalTheory.CompanionTheory.MM
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MM GlobalTheory.CompanionTheory.MM.NuFin
variable {R : Type} [CommRing R] {n : ℕ}

theorem GlobalTheory.CompanionTheory.MM.NuFin.image_eq (A Ai A' B Dm K3 K4 C : Matrix (Fin n) (Fin n) R) (O : AddSubgroup (Fin n → R))
    (hAiA : Ai * A = 1) (hC : A * C = B * A') (hD3 : Dm * K3 = -1) (hD4 : Dm * K4 = -C)
    (hset : {x | ∃ y ∈ O, ∃ y' ∈ O, x = K3 *ᵥ y + K4 *ᵥ y'} = (O : Set (Fin n → R))) :
    {x | ∃ y ∈ O.map (Matrix.mulVecLin A).toAddMonoidHom, ∃ y' ∈ O.map (Matrix.mulVecLin A').toAddMonoidHom,
        x = y + B *ᵥ y'} =
      (fun x => (A * Dm * Ai) *ᵥ x) '' (O.map (Matrix.mulVecLin A).toAddMonoidHom : Set (Fin n → R)) := by sorry
