-- Prove2me | Theorems.hex_3b.hex_d9.Thm_LateralTheory_EtaleTrace_Cov_jetIndep_dvd
-- name    : LateralTheory.EtaleTrace.Cov.jetIndep_dvd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:31:33.324266+00:00
-- url     : https://prove2.me/theorems/3bd96f75-1be2-5af1-b19e-0219983b9f2e
-- title:
--   Cov: jet Indep dvd
-- statement:
--   The Cov construction uses the jet Indep dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/JetIndepPf.lean#L36-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/JetIndepPf.lean#L36-L52

import Definitions.hex_94.hex_e0.Def_Development_EtaleCohomology_EtaleTrace_LCoverCut
import Definitions.hex_e4.hex_2d.Def_Development_EtaleCohomology_EtaleTrace_JetIndepPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.Cov
variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem LateralTheory.EtaleTrace.Cov.jetIndep_dvd {n p : ℕ} [CharP k p] (F : MvPolynomial (Fin n) k) (h : ∀ j, pderiv j F = 0)
    (α : Fin n →₀ ℕ) (hα : α ∈ F.support) (i : Fin n) : p ∣ α i := by sorry
