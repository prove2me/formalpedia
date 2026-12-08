-- Prove2me | Theorems.hex_07.hex_73.Thm_P2M_GlobalTheory_SphEis_isClosed_fixG__dcb2defb4e72
-- name    : P2M_GlobalTheory_SphEis_isClosed_fixG__dcb2defb4e72
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T06:09:46.349183+00:00
-- url     : https://prove2.me/theorems/0773ec0f-6882-5b5e-849a-64f0b249048c
-- title:
--   P2 M Global Theory Sph Eis is Closed fix G  dcb2defb4e72: P2 M Global Theory Sph Eis is Closed fix G  dcb2defb4e72
-- statement:
--   The P2 M Global Theory Sph Eis is Closed fix G  dcb2defb4e72 construction uses the P2 M Global Theory Sph Eis is Closed fix G  dcb2defb4e72 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsotropicFrameDecompositionSubgroupProperties.lean#L28-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsotropicFrameDecompositionSubgroupProperties.lean#L28-L34

import Mathlib
import Definitions.hex_56.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLv
import Definitions.hex_0f.hex_27.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LocallyCompactUnipFlag
import Definitions.hex_71.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicFrameDecompositionSubgroupProperties
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.EisLine GlobalTheory.SphEis
open GlobalTheory.ResLine (IsHt SemiLat)
open GlobalTheory.Doubling (absE npow)
open Formalism.UG (cT bc)
noncomputable section
open GlobalTheory GlobalTheory.SphEis
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {j m : ℕ}
  {C D : Matrix (Fin n) (Fin j) E} {Z : Matrix (Fin n) (Fin m) E} {J₀ : Matrix (Fin m) (Fin m) E}

theorem P2M_GlobalTheory_SphEis_isClosed_fixG__dcb2defb4e72 {k : ℕ} (X : Matrix (Fin n) (Fin k) E) : IsClosed (fixG σ J X : Set (GAd σ J)) := by sorry

alias «GlobalTheory».«SphEis».«isClosed_fixG'» := P2M_GlobalTheory_SphEis_isClosed_fixG__dcb2defb4e72
