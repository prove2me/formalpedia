-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.Polarisation.exists_perm_of_cnt_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T19:46:41.907719+00:00
-- url     : https://prove2.me/submissions/c090b44a-3122-4fe6-b467-0ed71fb8d5e1

import Mathlib
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NefFibOfIsNef
import Definitions.hex_5a.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsPermOfCntEq
import Theorems.hex_7f.hex_79.Thm_GlobalTheory_CompanionTheory_Polarisation_cnt_apply
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Polarisation
namespace GlobalTheory.CompanionTheory.Polarisation
theorem _root_.solution {ι : Type} {m : ℕ} {f g : Fin m → ι} (h : cnt f = cnt g) :
    ∃ σ : Equiv.Perm (Fin m), g = f ∘ σ := by
  classical
  have hc : ∀ i, Nonempty ({j // g j = i} ≃ {j // f j = i}) := fun i => by
    refine Fintype.card_eq.1 ?_
    rw [← cnt_apply, ← cnt_apply, h]
  let e : ∀ i, {j // g j = i} ≃ {j // f j = i} := fun i => (hc i).some
  refine ⟨Equiv.ofFiberEquiv e, ?_⟩
  funext j
  exact (Equiv.ofFiberEquiv_map e j).symm
end GlobalTheory.CompanionTheory.Polarisation
