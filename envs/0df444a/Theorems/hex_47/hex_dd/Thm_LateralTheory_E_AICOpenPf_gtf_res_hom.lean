-- Prove2me | Theorems.hex_47.hex_dd.Thm_LateralTheory_E_AICOpenPf_gtf_res_hom
-- name    : LateralTheory.E.AICOpenPf.gtf_res_hom
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:55:48.537588+00:00
-- url     : https://prove2.me/theorems/47dd4b30-ecb6-5a0c-8654-3e0d29af6662
-- title:
--   AICOpen Pf: gtf res hom
-- statement:
--   The AICOpen Pf construction uses the gtf res hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/AICOpenPf.lean#L35-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/AICOpenPf.lean#L35-L37

import Definitions.hex_d9.hex_50.Def_Development_EtaleCohomology_EtaleSheaves_SteinPf
import Definitions.hex_bd.hex_e2.Def_Development_EtaleCohomology_EtaleSheaves_AICOpenPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC Polynomial
open LateralTheory LateralTheory.E LateralTheory.E.AICOpenPf
open LateralTheory.E.t_E2Cut LateralTheory.E.SteinPf

theorem LateralTheory.E.AICOpenPf.gtf_res_hom {Z : Scheme.{0}} [IsIntegral Z] {U W : Z.Opens} (i : U ⟶ W) [Nonempty U] [Nonempty W] :
    (Z.germToFunctionField U).hom.comp (Z.presheaf.map i.op).hom = (Z.germToFunctionField W).hom := by sorry
