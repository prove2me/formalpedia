-- Prove2me | solution 1 for Formalism.ExponentWindows.G.graded_third_clause_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T05:45:46.530224+00:00
-- url     : https://prove2.me/submissions/76b7b22e-fb6f-4990-9810-d95bc1eadcbc

import Mathlib
import Definitions.hex_13.hex_82.Def_Formalism_DistinguishedUnitIdeals_ExistsConstOfInvariantMod
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Theorems.hex_e0.hex_f5.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_k2iii_core

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.G
open TensorProduct SlopeTestRemainingChoices
namespace Formalism.ExponentWindows.G
theorem _root_.solution : KillingPolynomialDegreeBound := by
  intro O _ B n V _ _ L c ell Λ r S LL _ _ Ks _ _ Δ D _ _ R ℓ hℓ hK s hs w hw
  have hpr : (R.lev s).γ (R.pr s (S.loc s w)) - R.pr s (S.loc s w) ∈
      Xi (Ks s) (fun i => R.Fil s (-i)) := by
    have := (R.mem_Nl s hs _).mp hw
    rwa [map_sub, R.pr_γ s hs s hs (S.loc s w)] at this
  have hδ : ∀ j, (R.lev s).δ j (R.pr s (S.loc s w)) - R.pr s (S.loc s w) ∈
      Xi (Ks s) (fun i => R.Fil s (-i)) := by
    intro j
    rw [R.pr_inv s hs (S.loc s w) j, sub_self]
    exact (Xi (Ks s) _).zero_mem
  obtain ⟨d, hd⟩ := k2iii_core (R.lev s) ℓ s hℓ (hK s hs).1 (hK s hs).2 (fun i => R.Fil s (-i))
    (R.pr s (S.loc s w)) hδ hpr
  obtain ⟨e0, he0⟩ := R.const d
  refine ⟨e0, (R.mem_Dc s hs e0).mpr ⟨d, he0⟩, ?_⟩
  rw [R.mem_Nl s hs, map_sub, he0 s hs]
  exact hd
end Formalism.ExponentWindows.G
