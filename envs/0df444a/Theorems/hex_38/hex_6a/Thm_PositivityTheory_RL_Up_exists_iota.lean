-- Prove2me | Theorems.hex_38.hex_6a.Thm_PositivityTheory_RL_Up_exists_iota
-- name    : PositivityTheory.RL.Up.exists_iota
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T22:57:00.163153+00:00
-- url     : https://prove2.me/theorems/386a5ed8-3dc3-5065-abc7-4893bf1b635b
-- title:
--   Up: exists iota
-- statement:
--   The Up construction uses the exists iota property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/GaussianSeminormBounds/RealSeminormFiltration/RLLieG.lean#L68-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/GaussianSeminormBounds/RealSeminormFiltration/RLLieG.lean#L68-L114

import Mathlib
import Definitions.hex_00.hex_dc.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLieE
import Definitions.hex_f4.hex_2c.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLieF
import Definitions.hex_51.hex_66.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLieG
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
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
open scoped TensorProduct Matrix Classical RealInnerProductSpace Real SchwartzMap
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift GlobalTheory.RealWeil Complex
open PositivityTheory PositivityTheory.RL PositivityTheory.RL.Up
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {α β κ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype κ]

theorem PositivityTheory.RL.Up.exists_iota (h : IsCMExt F E σ) (τ : ∀ w : InfinitePlace F, EmbOver E w) (J : Matrix β β (AE F E))
    (K : InfinitePlace F → Matrix β β ℂ)
    (hK : ∀ w (g : Matrix β β ℂ), gᴴ * K w * g = K w → gᵀ * J.map (piInf (τ w)) * g.map star = J.map (piInf (τ w))) :
    ∃ ι : SG K →* UG (cA σ) J, Continuous ι ∧ (∀ g, At (evI F) (((ι g).1 : Matrix β β (AE F E)) - 1)) ∧
      ∀ g w, ((ι g).1 : Matrix β β (AE F E)).map (piInf (τ w)) = g.1.1 w := by sorry
