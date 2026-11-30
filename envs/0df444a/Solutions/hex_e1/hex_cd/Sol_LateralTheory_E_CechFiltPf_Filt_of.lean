-- Prove2me | solution 1 for LateralTheory.E.CechFiltPf.Filt_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:01:09.543499+00:00
-- url     : https://prove2.me/submissions/d34ef664-2829-42ef-a38f-8f50c9d3217d

import Definitions.hex_c1.hex_a5.Def_Development_EtaleCohomology_EtaleSheaves_CechLevel
import Definitions.hex_25.hex_55.Def_Development_EtaleCohomology_EtaleSheaves_CechFiltPf
import Theorems.hex_80.hex_fd.Thm_LateralTheory_E_CechFiltPf_chains_isZero
import Theorems.hex_80.hex_15.Thm_LateralTheory_E_CechFiltPf_res_isZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.CechFiltPf
universe u v
namespace LateralTheory.E.CechFiltPf
theorem _root_.solution (hG : FiltGen.{2, 1}) : Filt := by
  intro R _ F E₀ E g n h
  apply hG ((chains R).map g) n (chains_isZero R E₀) (chains_isZero R E) (res_isZero R F)
  intro k hk
  obtain ⟨p, rfl⟩ : ∃ p : ℕ, k = -(p : ℤ) := ⟨(-k).toNat, by omega⟩
  exact h p
end LateralTheory.E.CechFiltPf
