-- Prove2me | Theorems.hex_33.hex_ec.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreNormMax_exists_lower_7419cbd357e6
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreNormMax_exists_lower_7419cbd357e6
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:21:50.771474+00:00
-- url     : https://prove2.me/theorems/33eccdef-472c-5763-91ea-222ee41b8021
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Norm Max exists lower 7419cbd357e6: P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Norm Max exists lower 7419cbd357e6
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Norm Max exists lower 7419cbd357e6 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Norm Max exists lower 7419cbd357e6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PFibreNormMax.lean#L39-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PFibreNormMax.lean#L39-L112

import Mathlib
import Definitions.hex_74.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFibreNormMax
import Definitions.hex_2a.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFibreNormPullback
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_ad.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedG
import Definitions.hex_2a.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PFibreNormMax
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.FibreNormMax
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreNormMax_exists_lower_7419cbd357e6 {P : Ideal (MRing ι)} (hP : IsMultiHomogIdeal P) {m : ℕ} (e : K → ℕ)
    (L : Fin m → MRing ι) (hL : ∀ j, IsMultiHomog (L j) e)
    (h0 : ∀ z ∈ mcPts P, ∃ j, eval z (map (Int.castRingHom ℂ) (L j)) ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ mcPts P,
      δ * ∏ k, ‖(fun i => z ⟨k, i⟩)‖ ^ e k ≤ ‖fun j => eval z (map (Int.castRingHom ℂ) (L j))‖ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«FibreNormMax».«exists_lower» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreNormMax_exists_lower_7419cbd357e6
