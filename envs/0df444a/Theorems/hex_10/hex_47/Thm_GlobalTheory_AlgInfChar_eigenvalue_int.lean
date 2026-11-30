-- Prove2me | Theorems.hex_10.hex_47.Thm_GlobalTheory_AlgInfChar_eigenvalue_int
-- name    : GlobalTheory.AlgInfChar.eigenvalue_int
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:06:42.918126+00:00
-- url     : https://prove2.me/theorems/10478801-e8a9-5132-9f53-0b0efa14f0ed
-- title:
--   Alg Inf Char: eigenvalue int
-- statement:
--   The Alg Inf Char construction uses the eigenvalue int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DualInfinitesimalCharacterRegular.lean#L364-L432
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DualInfinitesimalCharacterRegular.lean#L364-L432

import Mathlib
import Definitions.hex_b4.hex_8e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__WignerVanishingGL_a065ac49061e0780
import Definitions.hex_6c.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DualInfinitesimalCharacterRegular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Topology GlobalTheory.CuspRep GlobalTheory.GKCoh GlobalTheory.WignerGL
open GlobalTheory GlobalTheory.AlgInfChar
variable {E : Type} [Field E] [NumberField E] {a : ℕ}

theorem GlobalTheory.AlgInfChar.eigenvalue_int (Ξ : AlgRep E a) (τ : E →+* ℂ) (k : Fin a) (v : Fin Ξ.d → ℂ) (c : ℂ) (hv : v ≠ 0)
    (h : dualE Ξ τ k k *ᵥ v = c • v) : ∃ n : ℤ, c = (n : ℂ) := by sorry
