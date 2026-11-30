-- Prove2me | Theorems.hex_32.hex_56.Thm_LateralTheory_EtaleTrace_JetSpanPf_dpoly_mem
-- name    : LateralTheory.EtaleTrace.JetSpanPf.dpoly_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:32:37.388097+00:00
-- url     : https://prove2.me/theorems/3256be63-7326-4b75-bff0-c7dc23dbbfd9
-- title:
--   Jet Span Pf: dpoly mem
-- statement:
--   The Jet Span Pf construction uses the dpoly mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/JetSpanPf.lean#L48-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/JetSpanPf.lean#L48-L55

import Definitions.hex_94.hex_e0.Def_Development_EtaleCohomology_EtaleTrace_LCoverCut
import Definitions.hex_40.hex_f4.Def_Development_EtaleCohomology_EtaleTrace_JetSpanPf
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
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.JetSpanPf
variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem LateralTheory.EtaleTrace.JetSpanPf.dpoly_mem {n : ℕ} (v : Fin n → K) (i : Fin n) (hi : v i = 1) (g : MvPolynomial (Fin n) k) :
    KaehlerDifferential.D k K (aeval v g) ∈ T v := by sorry
