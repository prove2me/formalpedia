-- Prove2me | Theorems.hex_06.hex_d5.Thm_PositivityTheory_Xgf_exists_nsmul_mem_span_full_family
-- name    : PositivityTheory.Xgf.exists_nsmul_mem_span_full_family
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:07:36.548513+00:00
-- url     : https://prove2.me/theorems/06d527e7-2ac7-5a90-a5c0-695ae3278f23
-- title:
--   Xgf: exists nsmul mem span full family
-- statement:
--   The Xgf construction uses the exists nsmul mem span full family property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/ExistsNsmulMemSpanFullFamily.lean#L6-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/ExistsNsmulMemSpanFullFamily.lean#L6-L51

import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_6c.hex_72.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_ExistsNsmulMemSpanFullFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open PositivityTheory PositivityTheory.Xgf

theorem PositivityTheory.Xgf.exists_nsmul_mem_span_full_family {E : Type} [Field E] [NumberField E] {M : Type} [AddCommGroup M] [Module (𝓞 E) M]
    [Module.Finite (𝓞 E) M] [Module.IsTorsionFree (𝓞 E) M] {I : Type} [Fintype I] (e : I → M)
    (hcard : Fintype.card I = Module.finrank (𝓞 E) M) (he : LinearIndependent (𝓞 E) e) :
    ∃ n : ℕ, 0 < n ∧ ∀ y : M, n • y ∈ Submodule.span (𝓞 E) (Set.range e) := by sorry
