-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FibreCounting.chain_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:23:10.581759+00:00
-- url     : https://prove2.me/submissions/07316a96-699f-40ee-97ef-7e60e05d5853

import Mathlib
import Definitions.hex_3c.hex_eb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_SubMemOfIndQ
import Definitions.hex_bc.hex_8a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_OrthXflagMaps
import Theorems.hex_7c.hex_8f.Thm_Formalism_L2_SG_Pf_FibreCounting_orth_step
import Theorems.hex_8d.hex_76.Thm_Formalism_L2_SG_Pf_mem_orth_iff_td
import Theorems.hex_f7.hex_ca.Thm_Formalism_L2_SG_Pf_xflag_r
import Theorems.hex_2e.hex_9a.Thm_Formalism_L2_SG_Pf_xflag_zero_td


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
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FibreCounting
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
  {Λ : Submodule (𝓞 E) S.V} {T : E} {F : LFlag S r T} {n : S.V ≃ₗ[E] S.V}
namespace Formalism.L2.SG.Pf.FibreCounting
theorem _root_.solution (hn : n ∈ NLam Λ F) (i : ℕ) : ∀ x ∈ chainC F (i + 1), n x - x ∈ chainC F i := by
  intro x hx
  unfold chainC at hx ⊢
  by_cases h1 : i + 1 ≤ r
  · rw [if_pos h1] at hx
    rw [if_pos (by omega)]
    exact hn.2.1 i x hx
  · rw [if_neg h1] at hx
    by_cases h2 : i = r
    · subst h2
      rw [if_pos le_rfl]
      have e : 2 * i + 1 - (i + 1) = i := by omega
      rw [e, Formalism.L2.SG.Pf.xflag_r] at hx
      rw [Formalism.L2.SG.Pf.xflag_r]
      exact hn.2.2 x hx
    · rw [if_neg (by omega)]
      by_cases h3 : i ≤ 2 * r
      · have e1 : 2 * r + 1 - (i + 1) = 2 * r - i := by omega
        have e2 : 2 * r + 1 - i = (2 * r - i) + 1 := by omega
        rw [e1] at hx
        rw [e2]
        exact orth_step hn _ x hx
      · have e2 : 2 * r + 1 - i = 0 := by omega
        rw [e2, Formalism.L2.SG.Pf.mem_orth_iff_td]
        intro y hy
        rw [Formalism.L2.SG.Pf.xflag_zero_td, Submodule.mem_bot] at hy
        rw [hy, map_zero, LinearMap.zero_apply]
end Formalism.L2.SG.Pf.FibreCounting
