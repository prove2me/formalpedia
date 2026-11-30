-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.DN.determinant_norm_one_of_unit_disc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:28:58.609173+00:00
-- url     : https://prove2.me/submissions/e6389879-bff3-4f86-aeaa-1d6da2976c93

import Mathlib
import Definitions.hex_38.hex_3c.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThIndep
import Definitions.hex_5a.hex_b3.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThU
import Definitions.hex_1e.hex_59.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_DeterminantNormOneOfUnitDisc
import Theorems.hex_11.hex_36.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_DN_detId_mul_vol_le
import Theorems.hex_a0.hex_e0.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_DN_cS_cS
import Theorems.hex_58.hex_8d.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_DN_vol_mul_cS_le
import Theorems.hex_f5.hex_73.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_DN_vol_mul_cS_le_one
import Theorems.hex_c2.hex_e7.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_DN_sd_int
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.DN
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Matrix
variable (D : D7)
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.DN
theorem _root_.solution (hU : UnitDisc D) : DetIdealsKernelNormOne D := by
  intro N L L' _ hL hL'
  have mulc : ∀ 𝔞 𝔟 : IdE D, CU.cS D 𝔞 * CU.cS D 𝔟 ≤ CU.cS D (𝔞 * 𝔟) := by
    intro 𝔞 𝔟
    refine Submodule.mul_le.2 fun x hx y hy => ?_
    show D.host.conj (x * y) ∈ 𝔞 * 𝔟
    rw [map_mul]
    exact Submodule.mul_mem_mul hx hy
  have mono : ∀ 𝔞 𝔟 : IdE D, 𝔞 ≤ 𝔟 → CU.cS D 𝔞 ≤ CU.cS D 𝔟 := fun 𝔞 𝔟 h x hx => h hx
  have mm : ∀ a b c d : IdE D, a ≤ b → c ≤ d → a * c ≤ b * d := fun a b c d h h' =>
    Submodule.mul_le.2 fun x hx y hy => Submodule.mul_mem_mul (h hx) (h' hy)
  have h1 : 1 ≤ vol D L * CU.cS D (vol D L) := hU N L hL
  have h1' : 1 ≤ vol D L' * CU.cS D (vol D L') := hU N L' hL'
  have h2 : vol D L' * CU.cS D (vol D L') ≤ 1 := vol_mul_cS_le_one D L' (sd_int D hL')
  have h3 : vol D L' * CU.cS D (vol D L) ≤ detId D L L' := vol_mul_cS_le D L L' (sd_int D hL)
  have h4 : detId D L L' * vol D L ≤ vol D L' := detId_mul_vol_le D L L'
  refine ⟨CU.cS D (detId D L L'), fun x => Iff.rfl, le_antisymm ?_ ?_⟩
  · calc detId D L L' * CU.cS D (detId D L L')
          = detId D L L' * CU.cS D (detId D L L') * 1 := (mul_one _).symm
      _ ≤ detId D L L' * CU.cS D (detId D L L') * (vol D L * CU.cS D (vol D L)) :=
          mm _ _ _ _ le_rfl h1
      _ = (detId D L L' * vol D L) * (CU.cS D (detId D L L') * CU.cS D (vol D L)) := by ring
      _ ≤ vol D L' * CU.cS D (detId D L L' * vol D L) := mm _ _ _ _ h4 (mulc _ _)
      _ ≤ vol D L' * CU.cS D (vol D L') := mm _ _ _ _ le_rfl (mono _ _ h4)
      _ ≤ 1 := h2
  · calc (1 : IdE D) = 1 * 1 := (mul_one _).symm
      _ ≤ (vol D L' * CU.cS D (vol D L')) * (vol D L * CU.cS D (vol D L)) :=
          mm _ _ _ _ h1' h1
      _ = (vol D L' * CU.cS D (vol D L)) * (CU.cS D (vol D L') * vol D L) := by ring
      _ = (vol D L' * CU.cS D (vol D L)) * (CU.cS D (vol D L') * CU.cS D (CU.cS D (vol D L))) := by
          rw [cS_cS]
      _ ≤ (vol D L' * CU.cS D (vol D L)) * CU.cS D (vol D L' * CU.cS D (vol D L)) :=
          mm _ _ _ _ le_rfl (mulc _ _)
      _ ≤ detId D L L' * CU.cS D (detId D L L') := mm _ _ _ _ h3 (mono _ _ h3)
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.DN
