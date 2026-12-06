-- Prove2me | Theorems.hex_48.hex_8f.Thm_GlobalTheory_T_archimedean_normal_form_lattice
-- name    : GlobalTheory.T.archimedean_normal_form_lattice
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:30:47.726608+00:00
-- url     : https://prove2.me/theorems/488fd5da-df01-5434-9e48-e160cc678960
-- title:
--   T: archimedean normal form lattice
-- statement:
--   The T construction uses the archimedean normal form lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanNormalFormLatticeStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanNormalFormLatticeStatement.lean#L8-L9

import Mathlib
import Definitions.hex_a4.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanNormalFormLattice
import Mathlib
import Definitions.hex_51.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CombineApply
import Definitions.hex_04.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanNormalFormLatticeStatement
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
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Matrix TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.archimedean_normal_form_lattice : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Base F E) (n : ℕ) (J : Matrix (Fin n) (Fin n) E) (δ : E) (Φ : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.AE F E ≃+* (InfinitePlace F → ℂ) × (E ⊗[F] Formalism.MainNotions.S.Af F)) (ε : InfinitePlace F → Fin n → Bool) (P : InfinitePlace F → (Matrix (Fin n) (Fin n) ℂ)ˣ), IsCMExt F E σ → σ δ = -δ → δ ≠ 0 → (∀ i j, σ (J j i) = -J i j) → (∀ x : E, Φ (inclR (F := F) (AF F) x) = (fun w => (B.emb w).1 x, Formalism.UG.inclE (F := F) (Formalism.MainNotions.S.Af F) x)) → (∀ z, Φ (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.cA σ z) = (fun w => star ((Φ z).1 w), Formalism.UG.sigR σ (Formalism.MainNotions.S.Af F) (Φ z).2)) → (∀ w, ((P w : Matrix (Fin n) (Fin n) ℂ))ᴴ * (δ • J.map σ).map (B.emb w).1 * (P w : Matrix (Fin n) (Fin n) ℂ) = Formalism.REAL.Jm (ε w)) → ∀ (hU : ∀ x, GlobalTheory.ThKUTr.rawT Φ ε P (Formalism.UG.UPts σ (δ • J.map σ) (Formalism.MainNotions.S.Af F)) x ∈ UG (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.cA σ) (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.incM F J)), Function.Surjective (GlobalTheory.ThKUTr.trHom σ J Φ ε P (Formalism.UG.UPts σ (δ • J.map σ) (Formalism.MainNotions.S.Af F)) hU) := by sorry
