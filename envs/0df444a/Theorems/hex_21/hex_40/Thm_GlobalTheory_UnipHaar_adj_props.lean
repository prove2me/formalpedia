-- Prove2me | Theorems.hex_21.hex_40.Thm_GlobalTheory_UnipHaar_adj_props
-- name    : GlobalTheory.UnipHaar.adj_props
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:20:45.993204+00:00
-- url     : https://prove2.me/theorems/2140b5e3-64e2-54f2-a5f3-18ea943dee54
-- title:
--   Unip Haar: adj props
-- statement:
--   The Unip Haar construction uses the adj props property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianAdjointInvolution.lean#L49-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianAdjointInvolution.lean#L49-L129

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_20.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Idem3
import Definitions.hex_c7.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianAdjointInvolution
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.UnipHaar
noncomputable section
open GlobalTheory GlobalTheory.UnipHaar

theorem GlobalTheory.UnipHaar.adj_props : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ) (J : Matrix (Fin n) (Fin n) E), (∀ x, σ (σ x) = x) → (∀ i j, σ (J j i) = -J i j) → J.det ≠ 0 → Continuous (adj σ J) ∧ (∀ X Y, adj σ J (X * Y) = adj σ J Y * adj σ J X) ∧ (∀ X, adj σ J (adj σ J X) = X) ∧ (∀ X ∈ ((inclR (F := F) (E := E) (AF F)).mapMatrix (m := Fin n)).range, adj σ J X ∈ ((inclR (F := F) (E := E) (AF F)).mapMatrix (m := Fin n)).range) ∧ ∀ X, adj σ J X * X = 1 ↔ Xᵀ * incM F J * X.map (cA σ) = incM F J := by sorry
