-- Prove2me | Theorems.hex_45.hex_f5.Thm_GlobalTheory_IdxAll_index_bound_all
-- name    : GlobalTheory.IdxAll.index_bound_all
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:41:26.929662+00:00
-- url     : https://prove2.me/theorems/45f5a314-bbce-5c77-b898-c72a0544fa96
-- title:
--   Idx All: index bound all
-- statement:
--   The Idx All construction uses the index bound all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IndexBoundAll.lean#L37-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IndexBoundAll.lean#L37-L60

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_27.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_PosIndexMapEqCardOfCongrDiagonal
import Definitions.hex_08.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndexBoundAll
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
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
open scoped Matrix
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
open GlobalTheory GlobalTheory.IdxAll

theorem GlobalTheory.IdxAll.index_bound_all : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ →
  ∀ (emb : ∀ w : InfinitePlace F, EmbOver E w) {n : ℕ} (J : Matrix (Fin n) (Fin n) E), (∀ i j, σ (J j i) = -J i j) → ∀ k : ℕ,
  (∀ w, k ≤ GlobalTheory.Inertia.posIndex (Complex.I • J.map (emb w).1) ∧ k ≤ GlobalTheory.Inertia.negIndex (Complex.I • J.map (emb w).1)) →
  ∀ τ : E →+* ℂ, k ≤ GlobalTheory.Inertia.posIndex (Complex.I • J.map τ) ∧ k ≤ GlobalTheory.Inertia.negIndex (Complex.I • J.map τ) := by sorry
