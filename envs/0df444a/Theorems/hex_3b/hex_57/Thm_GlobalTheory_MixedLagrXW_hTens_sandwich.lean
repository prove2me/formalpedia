-- Prove2me | Theorems.hex_3b.hex_57.Thm_GlobalTheory_MixedLagrXW_hTens_sandwich
-- name    : GlobalTheory.MixedLagrXW.hTens_sandwich
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:04:07.956921+00:00
-- url     : https://prove2.me/theorems/3b5705a0-eb46-5d80-9ada-e1d60218976e
-- title:
--   Mixed Lagr XW: h Tens sandwich
-- statement:
--   The Mixed Lagr XW construction uses the h Tens sandwich property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawPairAdaptedPlanes.lean#L15-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawPairAdaptedPlanes.lean#L15-L24

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_db.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairDescendsAlongAdaptedPlane
import Definitions.hex_ca.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawPairAdaptedPlanes
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.MixedLagrXW

theorem GlobalTheory.MixedLagrXW.hTens_sandwich {R E : Type} [CommRing R] [CommRing E] [Algebra R E] (c : E →ₐ[R] E)
    {α β γ δ γ' δ' : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ] [Fintype δ]
    [Fintype γ'] [Fintype δ'] (JA : Matrix α α E) (JB : Matrix β β E)
    (P : Matrix α γ E) (Z : Matrix γ δ E) (Q : Matrix β δ E) (P' : Matrix α γ' E) (Z' : Matrix γ' δ' E) (Q' : Matrix β δ' E) :
    hTens c JA JB (P * Z * Qᵀ) (P' * Z' * Q'ᵀ) =
      Matrix.trace (Zᵀ * (Pᵀ * JA * P'.map c) * Z'.map c * (Qᵀ * JB * Q'.map c)ᵀ) := by sorry
