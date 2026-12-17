-- Prove2me | Theorems.hex_47.hex_1d.Thm_GlobalTheory_HermFrame_mdel_conn_inv_sub
-- name    : GlobalTheory.HermFrame.mdel_conn_inv_sub
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T23:19:55.736031+00:00
-- url     : https://prove2.me/theorems/471dadcc-9f48-5379-b5e1-85fdaf627873
-- title:
--   Herm Frame: mdel conn inv sub
-- statement:
--   The Herm Frame construction uses the mdel conn inv sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HolomorphicDerivChernConnectionInverseSymmetricG.lean#L39-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HolomorphicDerivChernConnectionInverseSymmetricG.lean#L39-L65

import Mathlib
import Definitions.hex_2d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLieBase
import Definitions.hex_c4.hex_5c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgePeriodGram
import Definitions.hex_73.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HolomorphicDerivChernConnectionInverseSymmetricG
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexOrder Topology
open GlobalTheory GlobalTheory.HermFrame
open Filter

theorem GlobalTheory.HermFrame.mdel_conn_inv_sub {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] {g : ℕ} (H : E → Matrix (Fin g) (Fin g) ℂ) (z : E)
    (h2 : MContDiffAt 2 H z) (hu : IsUnit (H z).det) (hs : ∀ᶠ x in 𝓝 z, (H x).IsSymm) (ξ η : E) :
    mdel (fun x => conn (fun y => (H y)⁻¹) x η) z ξ
      - mdel (fun x => conn (fun y => (H y)⁻¹) x ξ) z η
      = -(conn H z η * conn H z ξ - conn H z ξ * conn H z η)ᵀ := by sorry
