-- Prove2me | Theorems.hex_43.hex_89.Thm_GlobalTheory_BigNZ_exists_I_ne_zero_kind
-- name    : GlobalTheory.BigNZ.exists_I_ne_zero_kind
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T14:04:24.192846+00:00
-- url     : https://prove2.me/theorems/43893c48-a43d-57fa-85ea-64ecf3dc876c
-- title:
--   Big NZ: exists I ne zero kind
-- statement:
--   The Big NZ construction uses the exists I ne zero kind property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsINeZeroKind.lean#L255-L278
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsINeZeroKind.lean#L255-L278

import Mathlib
import Definitions.hex_69.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLagrModelOfIsLin
import Definitions.hex_52.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCompactSupportFinprodSchwartzBruhatFiniteAdel
import Definitions.hex_b4.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantFinprodSchwartzBruhatFiniteAdel
import Definitions.hex_4d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorPureTensorComponentAtPlace
import Definitions.hex_5e.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsINeZeroKind
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BigNZ
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField MeasureTheory Filter Topology
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped TensorProduct Classical
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {a a' : ℕ} {B : Base F E} {G : Geo σ a a'} {X : Chars F E} {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W}
  {R : RealMaps F a a'} {Rf : FinMaps F a a'}

theorem GlobalTheory.BigNZ.exists_I_ne_zero_kind (hM : IsMatched B G X om om' R Rf) (hc : OneConst B G X om om' R Rf)
    (hco : Coinv B G X om om' Rf) {H : Set (UA σ G.W.J)} (hmul : ∀ x ∈ H, ∀ y ∈ H, x * y ∈ H)
    (P : ∀ v : Pl F, ((Fin a × Fin (a + a') → Fv F v) → ℂ) → Prop)
    (hP : ∀ v ∈ X.T, ∀ φ₀ ∈ SB _, ∃ φ₂ ∈ SB _, P v φ₂ ∧ ∃ k ∈ H, ∃ φ₃ ∈ SB _,
      Acts (evFin F v) (om (1, k)) φ₂ φ₃ ∧ Rf.p v φ₃ = Rf.p v φ₀)
    {f} (hf : f ∈ G.M.Pol B.ψ B.emb)
    (h0 : ∃ φ, IsFinPart G.M X.T φ ∧ ∃ g ∈ H, G.M.I om (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure f φ) g ≠ 0) :
    ∃ φ, IsFinPart G.M X.T φ ∧ (∀ v ∈ X.T, P v (φ v)) ∧ ∃ g ∈ H, G.M.I om (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure f φ) g ≠ 0 := by sorry
