-- Prove2me | Theorems.hex_29.hex_30.Thm_LateralTheory_E_SecPrePf_toSheafify_bij
-- name    : LateralTheory.E.SecPrePf.toSheafify_bij
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T09:42:06.863306+00:00
-- url     : https://prove2.me/theorems/2930646a-817f-5bf9-933a-5e1c7b40040e
-- title:
--   Sec Pre Pf: to Sheafify bij
-- statement:
--   The Sec Pre Pf construction uses the to Sheafify bij property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SecPrePf.lean#L80-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SecPrePf.lean#L80-L111

import Definitions.hex_16.hex_3c.Def_Development_EtaleCohomology_EtaleSheaves_SHEqvPf
import Definitions.hex_41.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_SecPrePf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC Opposite
open LateralTheory LateralTheory.E LateralTheory.E.SecPrePf
open LateralTheory.E.t_E3Cut
variable {R : Type} [CommRing R]

theorem LateralTheory.E.SecPrePf.toSheafify_bij (U : Scheme.{0})
    (hU : ∀ {V : Scheme.{0}} (h : U ⟶ V) (S : Sieve V), S ∈ Scheme.etaleTopology V → S.arrows h)
    (P : Scheme.{0}ᵒᵖ ⥤ ModuleCat.{1} (ULift.{1} R)) :
    Function.Bijective ((toSheafify Scheme.etaleTopology P).app (op U)).hom := by sorry
