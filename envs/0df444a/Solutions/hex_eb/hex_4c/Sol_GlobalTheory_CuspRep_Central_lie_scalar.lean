-- Prove2me | solution 1 for GlobalTheory.CuspRep.Central.lie_scalar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T09:59:39.438188+00:00
-- url     : https://prove2.me/submissions/28051ccf-fc46-4708-928b-a4733c776681

import Mathlib
import Definitions.hex_67.hex_88.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsUnitaryOfCharIff
import Definitions.hex_33.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_QdetTopThreeOrders
import Definitions.hex_fd.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHasCentChar
import Theorems.hex_33.hex_c3.Thm_GlobalTheory_CuspRep_Central_lie_mem_Zalg
import Theorems.hex_ed.hex_f2.Thm_GlobalTheory_CuspRep_Central_lie_act
import Theorems.hex_10.hex_a4.Thm_GlobalTheory_CuspRep_RankOne_lie_act
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_CuspRep_RankOne_lie_mem_Zalg
import Theorems.hex_22.hex_e0.Thm_GlobalTheory_CuspRep_RankOne_scalar_of_finite


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.Central
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.CuspRep.Central
theorem _root_.solution (π : CuspSub E a) (z : Cinf E) : ∃ c : ℂ, ∀ ψ ∈ π.V, lie E a (scL a z) ψ = c • ψ := by
  obtain ⟨φ, hφ, h0⟩ := (Submodule.ne_bot_iff _).1 π.ne_bot
  have := (π.cusp φ hφ).1.zfin
  exact RankOne.scalar_of_finite π _ (lie_act z) (π.stable (.lie _)) hφ h0
    (Submodule.span ℂ ((fun z : Module.End ℂ (Sm E a) => z φ) '' Zalg E a)) fun i =>
      Submodule.subset_span ⟨_, pow_mem (lie_mem_Zalg z) i, rfl⟩
end GlobalTheory.CuspRep.Central
