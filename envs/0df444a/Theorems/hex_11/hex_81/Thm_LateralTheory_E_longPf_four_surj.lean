-- Prove2me | Theorems.hex_11.hex_81.Thm_LateralTheory_E_longPf_four_surj
-- name    : LateralTheory.E.longPf.four_surj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:30:14.133028+00:00
-- url     : https://prove2.me/theorems/11814dec-5b70-595f-8f53-1a596883052b
-- title:
--   long Pf: four surj
-- statement:
--   The long Pf construction uses the four surj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/longPf.lean#L28-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/longPf.lean#L28-L42

import Definitions.hex_87.hex_f7.Def_Development_EtaleCohomology_EtaleSheaves_CxDescPf
import Definitions.hex_f3.hex_30.Def_Development_EtaleCohomology_EtaleSheaves_longPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.longPf
open LateralTheory.E.CxDescPf

theorem LateralTheory.E.longPf.four_surj {B C D E B' C' D' E' : Type*} [AddCommGroup B] [AddCommGroup C] [AddCommGroup D] [AddCommGroup E]
    [AddCommGroup B'] [AddCommGroup C'] [AddCommGroup D'] [AddCommGroup E']
    (β : B →+ C) (γ : C →+ D) (δ : D →+ E) (β' : B' →+ C') (γ' : C' →+ D') (δ' : D' →+ E')
    (b : B →+ B') (c : C →+ C') (d : D →+ D') (e : E →+ E')
    (h2' : Function.Exact β' γ') (h3 : Function.Exact γ δ) (h3' : Function.Exact γ' δ')
    (s2 : ∀ x, c (β x) = β' (b x)) (s3 : ∀ x, d (γ x) = γ' (c x)) (s4 : ∀ x, e (δ x) = δ' (d x))
    (hb : Function.Surjective b) (hd : Function.Surjective d) (he : Function.Injective e) : Function.Surjective c := by sorry
