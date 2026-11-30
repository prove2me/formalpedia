-- Prove2me | Theorems.hex_06.hex_9d.Thm_GlobalTheory_AlgInfChar_exists_nat_of_primitive
-- name    : GlobalTheory.AlgInfChar.exists_nat_of_primitive
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:05:49.924897+00:00
-- url     : https://prove2.me/theorems/069d3674-740a-5b32-bc97-763daa2528d9
-- title:
--   Alg Inf Char: exists nat of primitive
-- statement:
--   The Alg Inf Char construction uses the exists nat of primitive property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DualInfinitesimalCharacterRegular.lean#L40-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DualInfinitesimalCharacterRegular.lean#L40-L82

import Mathlib
import Definitions.hex_b4.hex_8e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__WignerVanishingGL_a065ac49061e0780
import Definitions.hex_6c.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DualInfinitesimalCharacterRegular
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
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
open NumberField Matrix Topology GlobalTheory.CuspRep GlobalTheory.GKCoh GlobalTheory.WignerGL
open GlobalTheory GlobalTheory.AlgInfChar
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem GlobalTheory.AlgInfChar.exists_nat_of_primitive (e f h : Module.End ℂ V) (hef : e * f - f * e = h) (hf : h * f - f * h = (-2 : ℂ) • f)
    (v : V) (μ : ℂ) (hv : v ≠ 0) (he : e v = 0) (hh : h v = μ • v) : ∃ m : ℕ, μ = (m : ℂ) := by sorry
