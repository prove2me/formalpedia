-- Prove2me | Theorems.hex_00.hex_39.Thm_BaseChangeColon_BC_ram_colon
-- name    : BaseChangeColon.BC.ram_colon
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:23:10.068098+00:00
-- url     : https://prove2.me/theorems/00399ce4-f4d9-46be-b920-d96a13ce23e5
-- title:
--   BC: ram colon
-- statement:
--   The BC construction uses the ram colon property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/IdealCycleValues/FlatColon.lean#L52-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/IdealCycleValues/FlatColon.lean#L52-L166

import Mathlib
import Definitions.hex_20.hex_79.Def_Development_WeilBound_CoreStatements_IdealCycleValues_FlatColon
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BaseChangeColon BaseChangeColon.BC
open MvPolynomial
attribute [local instance] MvPolynomial.algebraMvPolynomial

theorem BaseChangeColon.BC.ram_colon {O O' σ : Type} [CommRing O] [CommRing O'] [IsDomain O'] [Algebra O O'] (ϖ : O)
    (hm : (Ideal.span {ϖ}).IsMaximal) (ϖ' : O') (h0 : ϖ' ≠ 0) (u : O'ˣ) (e k : ℕ)
    (he : algebraMap O O' ϖ = u * ϖ' ^ e) (hk : k < e) (J : Ideal (MvPolynomial σ O))
    (hJ : C ϖ ∈ J) (g : MvPolynomial σ O')
    (hg : C ϖ' ^ k * g ∈ J.map (MvPolynomial.map (algebraMap O O'))) :
    g ∈ J.map (MvPolynomial.map (algebraMap O O')) ⊔ Ideal.span {C ϖ'} := by sorry
