-- Prove2me | Theorems.hex_39.hex_da.Thm_GlobalTheory_LeviCols_key
-- name    : GlobalTheory.LeviCols.key
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:53:51.30555+00:00
-- url     : https://prove2.me/theorems/39dad651-9b7f-5e4c-8b99-bb460f8f1773
-- title:
--   Levi Cols: key
-- statement:
--   The Levi Cols construction uses the key property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HyperbolicComplementNondegenerate.lean#L12-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HyperbolicComplementNondegenerate.lean#L12-L83

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_93.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarOfIsCompact
import Definitions.hex_dc.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatHomOfGAdSymm
import Definitions.hex_ec.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicComplementNondegenerate
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.LeviCols

theorem GlobalTheory.LeviCols.key {R : Type} [CommRing R] (c : R →+* R) {n m : ℕ} (J' : Matrix (Fin n) (Fin n) R)
    (J₁' : Matrix (Fin m) (Fin m) R) (Xc Yc : Matrix (Fin n) (Fin 1) R) (I : Matrix (Fin n) (Fin m) R)
    (hXX : Xcᵀ * J' * Xc.map c = 0) (hYX : Ycᵀ * J' * Xc.map c = 1) (hIX : Iᵀ * J' * Xc.map c = 0)
    (hXI : Xcᵀ * J' * I.map c = 0) (hJ1 : Iᵀ * J' * I.map c = J₁') (hdet : IsUnit J₁'.det)
    (span : ∀ z : Fin n → R, ∃ (a b : R) (w : Fin m → R), z = a • (fun i => Xc i 0) + I *ᵥ w + b • (fun i => Yc i 0))
    (Q : Matrix (Fin n) (Fin n) R) (hQ : Qᵀ * J' * Q.map c = J') (a : R) (ha : IsUnit (c a))
    (hQX : Q * Xc = a • Xc) :
    ∃ G0 : Matrix (Fin m) (Fin m) R, IsUnit G0.det ∧ G0ᵀ * J₁' * G0.map c = J₁' ∧
      ∃ A : Matrix (Fin 1) (Fin m) R, Q * I = Xc * A + I * G0 := by sorry
