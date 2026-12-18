-- Prove2me | solution 1 for RobustTechReg.lemma_5
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @amenyxia
-- created : 2026-12-18T06:39:47.09541+00:00
-- url     : https://prove2.me/submissions/6a278bd9-fc2b-4532-8488-3cdfb4fde252
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome
import Theorems.hex_7f.hex_9e.Thm_RobustTechReg_proposition_1

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open RobustTechReg

theorem solution {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace} (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (φ : L.Lvl → Ω → EReal) (hφ : SolvesD S φ) (ℓ : Ω → L.Lvl)
    (hℓ : IsStopLevel S.G ℓ) (hle : ∀ᵐ ω ∂M.P, ℓ ω ≤ ℓbar ω) :
    ∀ᵐ ω ∂M.P, φ (ℓbar ω) ω ≤ φ (ℓ ω) ω := by
  have h := (proposition_1 S ℓbar hℓbar huniq φ hφ.1).mp hφ
  rcases h with hlwo | hfq
  · exact hlwo.2 ℓ hℓ hle
  · rcases hfq with ⟨α, _, hα⟩
    have hbot := hα ℓbar hℓbar.1.1
    filter_upwards [hbot] with ω hω
    rw [hω]
    simp only [floorQuota, ↓reduceIte, EReal.bot_add]
    exact bot_le
