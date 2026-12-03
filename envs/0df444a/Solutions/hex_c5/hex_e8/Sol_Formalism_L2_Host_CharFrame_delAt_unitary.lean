-- Prove2me | solution 1 for Formalism.L2.Host.CharFrame.delAt_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T05:29:36.267429+00:00
-- url     : https://prove2.me/submissions/fba67be0-fe9b-4750-aa7f-4bf898bf5b93

import Definitions.hex_21.hex_f1.Def_Formalism_LocalRingCardinality_DataNChTie
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_bc.hex_e0.Def_Formalism_LocalToGlobal_UnitaryNorms_CharGal
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR
open Formalism Formalism.L2 Formalism.L2.Host
open Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.ConjugateSelfDual ReciprocityTheory.Gal
namespace Formalism.L2.Host
namespace CharFrame
theorem _root_.solution {D : D7} (C : CharFrame D) (l : ℕ) : (C.delAt l).IsUnitary := by

  have key : ∀ χ : HChar D.host.E, (∃ n : ℕ, 0 < n ∧ χ.OrderDvd n) → χ.IsUnitary := by
    rintro χ ⟨n, hn, hχ⟩ x
    have hχ' : χ ^ n = 1 := hχ
    have h1 : (χ.1 x) ^ n = 1 := by
      have := congrArg (fun ψ : HChar D.host.E => ψ.1 x) hχ'
      exact this
    have h2 : ‖((χ.1 x : ℂˣ) : ℂ)‖ ^ n = 1 := by
      rw [← norm_pow, ← Units.val_pow_eq_pow_val, h1, Units.val_one, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').1 h2
  unfold CharFrame.delAt
  split
  · exact key _ C.isDel'.fin
  · exact key _ C.isDel.fin
end CharFrame
end Formalism.L2.Host
