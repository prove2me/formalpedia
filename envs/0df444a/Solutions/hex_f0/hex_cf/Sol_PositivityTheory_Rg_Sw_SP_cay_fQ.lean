-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.SP.cay_fQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:16:01.204559+00:00
-- url     : https://prove2.me/submissions/c6614e20-8a78-4023-9945-47c4d7932bfc

import Mathlib
import Definitions.hex_4d.hex_10.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MinorFormulas_BridgeC
import Definitions.hex_e9.hex_2f.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MinorFormulas_Bridge
import Theorems.hex_c6.hex_11.Thm_PositivityTheory_Rg_Sw_SP_an_fQ
import Theorems.hex_33.hex_99.Thm_PositivityTheory_Rg_Sw_SP_iter_fQ
import Theorems.hex_20.hex_53.Thm_PositivityTheory_Rg_Sw_SP_opsSeq_eq
import Theorems.hex_da.hex_56.Thm_PositivityTheory_Rg_Sw_SP_fQ_linear

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Filter Topology
open scoped ContDiff
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.SP
open PositivityTheory.Rg.Sw.WR PositivityTheory.Rg.Sw.WR.Z
variable {n : ℕ}
namespace PositivityTheory.Rg.Sw.SP
theorem _root_.solution (s : ℂ) (hs : s = 1 ∨ s = -1) (z : ℂ) (m : ℕ) (Q : Fm n) (x : MC n) (hx : x ∈ OmS s) :
    cay (fQ s z m Q) x = fQ s z m (cayF s m Q) x := by
  have hc : ContDiffAt ℂ ω (fQ s z m Q) x := (an_fQ s z m Q x hx).contDiffAt
  have hperm : ∀ σ : Equiv.Perm (Fin n), iteratedFDeriv ℂ n (fQ s z m Q) x (fun k => eU (σ k) k) =
      iteratedFDeriv ℂ n (fQ s z m Q) x (fun k => eU k (σ⁻¹ k)) := by
    intro σ
    have := hc.iteratedFDeriv_comp_perm (fun k => eU k (σ⁻¹ k)) σ
    rw [← this]
    congr 1
    funext k
    simp
  simp only [cay, hperm]
  rw [← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n)))]
  simp only [Equiv.inv_apply, inv_inv, Equiv.Perm.sign_inv]
  have hI : ∀ σ : Equiv.Perm (Fin n), iteratedFDeriv ℂ n (fQ s z m Q) x (fun k => eU k (σ k)) =
      fQ s z m (opsSeq s m n (fun k => (k, σ k)) Q) x := fun σ => iter_fQ s hs z m n (fun k => (k, σ k)) Q x hx
  simp only [hI, opsSeq_eq]
  rw [cayF, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply]
  rw [fQ_linear]
end PositivityTheory.Rg.Sw.SP
