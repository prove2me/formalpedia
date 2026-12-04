-- Prove2me | solution 1 for UpperTheory.V.Af.KLev_le_of_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:16:38.374814+00:00
-- url     : https://prove2.me/submissions/52776df3-f28d-468f-9ecc-869cf17dfa29

import Mathlib
import Definitions.hex_5c.hex_fa.Def_GroundTheory_AutomorphicForms_AdelicGLn
import Definitions.hex_99.hex_db.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_BlochKatoSelmerVanishes
import Definitions.hex_30.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_KLevTop
import Theorems.hex_ba.hex_ea.Thm_UpperTheory_V_Af_mem_KLev

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspRep
open UpperTheory UpperTheory.V UpperTheory.V.Af
variable {F : Type} [Field F] [NumberField F] {n M N : ℕ}
namespace UpperTheory.V.Af
theorem _root_.solution (h : M ∣ N) : KLev F n N ≤ KLev F n M := by
  obtain ⟨c, rfl⟩ := h
  intro g hg
  obtain ⟨ha, hb, hc⟩ := mem_KLev.1 hg
  refine mem_KLev.2 ⟨ha, hb, fun a b => ?_⟩
  obtain ⟨y, hy, e⟩ := hc a b
  exact ⟨c * y, mul_mem (natCast_mem _ c) hy, by rw [e, Nat.cast_mul, mul_assoc]⟩
end UpperTheory.V.Af
