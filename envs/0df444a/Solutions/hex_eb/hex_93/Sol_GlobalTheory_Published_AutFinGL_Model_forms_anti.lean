-- Prove2me | solution 1 for GlobalTheory.Published.AutFinGL.Model.forms_anti
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:22:56.055872+00:00
-- url     : https://prove2.me/submissions/bbb4ccbd-26a5-42ed-9b93-115591e4e3ee

import Mathlib
import Definitions.hex_a3.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsSpanFormsNeBot_6dc011777b75f87a
import Definitions.hex_53.hex_bc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__FiniteRankZero_3e3ee63b7f423cb8

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep Formalism.L2.Host
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.AutFinGL GlobalTheory.Published.AutFinGL.Model
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.Published.AutFinGL.Model
theorem _root_.solution {L L' : Subgroup (GL (Fin a) (Af E))} (h : L ≤ L') {W : Type} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ (Kinf E a) W) (c : (E →+* ℂ) → ℂ → ℂ) : forms L' ρ c ⊆ forms L ρ c :=
  fun _ hφ => ⟨hφ.1, fun k hk => hφ.2.1 k (h hk), hφ.2.2⟩
end GlobalTheory.Published.AutFinGL.Model
