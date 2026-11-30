-- Prove2me | Theorems.hex_41.hex_c7.Thm_LateralTheory_EtaleTrace_Cov_pf_finrank
-- name    : LateralTheory.EtaleTrace.Cov.pf_finrank
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:31:01.53303+00:00
-- url     : https://prove2.me/theorems/41c7c097-ce58-5e51-aced-b9297391b5a6
-- title:
--   Cov: pf finrank
-- statement:
--   The Cov construction uses the pf finrank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/ProjectPf.lean#L17-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/ProjectPf.lean#L17-L23

import Definitions.hex_94.hex_e0.Def_Development_EtaleCohomology_EtaleTrace_LCoverCut
import Definitions.hex_7c.hex_c8.Def_Development_EtaleCohomology_EtaleTrace_ProjectPf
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

theorem LateralTheory.EtaleTrace.Cov.pf_finrank {k K : Type} [Field k] [Field K] [Algebra k K] (d : ℕ) (hd : Module.finrank K Ω[K⁄k] = d)
    {n : ℕ} (v : Fin n → K) (hv : Submodule.span K (Set.range (jet k v)) = ⊤) :
    Module.Finite K (K × Ω[K⁄k]) ∧ Module.finrank K (K × Ω[K⁄k]) = d + 1 := by sorry
