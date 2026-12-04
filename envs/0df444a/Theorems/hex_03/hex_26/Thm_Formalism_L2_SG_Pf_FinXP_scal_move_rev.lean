-- Prove2me | Theorems.hex_03.hex_26.Thm_Formalism_L2_SG_Pf_FinXP_scal_move_rev
-- name    : Formalism.L2.SG.Pf.FinXP.scal_move_rev
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:13:49.028779+00:00
-- url     : https://prove2.me/theorems/03266ba0-a25c-5297-9c9a-12d2ec106f68
-- title:
--   Fin XP: scal move rev
-- statement:
--   The Fin XP construction uses the scal move rev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/PairTiesPf.lean#L16-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/PairTiesPf.lean#L16-L83

import Mathlib
import Definitions.hex_35.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_XLeSpanEXLam
import Definitions.hex_c9.hex_b4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_PairTiesPf
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.PackageTie2
  Formalism.L2.SG.Full
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FinXP
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}

theorem Formalism.L2.SG.Pf.FinXP.scal_move_rev {Λ : Submodule (𝓞 E) S.V} {F : LFlag S r T} {G₁ G₂ K₁ K₂ : LFlag S r T'}
    {n₁ n₂ m₁ m₂ β τ : S.V ≃ₗ[E] S.V}
    (hn₁ : n₁ ∈ NLam Λ F) (hn₂ : n₂ ∈ NLam Λ F) (hm₁ : m₁ ∈ NLam Λ G₁) (hm₂ : m₂ ∈ NLam Λ G₂)
    (hf₁ : ∀ a, frame K₁ a = n₁ (m₁ (frame G₁ a))) (hz₁ : K₁.zt = n₁ (m₁ G₁.zt))
    (hf₂ : ∀ a, frame K₂ a = n₂ (m₂ (frame G₂ a))) (hz₂ : K₂.zt = n₂ (m₂ G₂.zt))
    (hLF : IsLift Λ F) (hL₁ : IsLift Λ G₁) (hL₂ : IsLift Λ G₂)
    (hβ : β ∈ Formalism.HermitianLatticesTheory.isom S.hT) (hβX : (Xsp G₁).map (β : S.V →ₗ[E] S.V) = Xsp G₂)
    (hτX : ∀ x ∈ Xsp G₁, τ x ∈ Xsp G₁) (hτ : ∀ x ∈ orth S (Xsp G₁), τ x - x ∈ Xsp G₁)
    (hS : IsScalar Λ F K₁ K₂ (n₂ * m₂ * β * τ * m₁⁻¹ * n₁⁻¹)) : IsScalar Λ F G₁ G₂ β := by sorry
