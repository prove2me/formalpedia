-- Prove2me | Theorems.hex_2c.hex_cd.Thm_P2M_LateralTheory_E_H2CurveOrder_comp_nsmul__8c34a1b771c4
-- name    : P2M_LateralTheory_E_H2CurveOrder_comp_nsmul__8c34a1b771c4
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T21:59:31.951601+00:00
-- url     : https://prove2.me/theorems/2ccd104e-1cf5-542d-95f6-2766a115afed
-- title:
--   P2 M Lateral Theory E H2 Curve Order comp nsmul  8c34a1b771c4: P2 M Lateral Theory E H2 Curve Order comp nsmul  8c34a1b771c4
-- statement:
--   The P2 M Lateral Theory E H2 Curve Order comp nsmul  8c34a1b771c4 construction uses the P2 M Lateral Theory E H2 Curve Order comp nsmul  8c34a1b771c4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/ResMapNsmulHomotopy.lean#L33-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/ResMapNsmulHomotopy.lean#L33-L37

import Definitions.hex_0d.hex_aa.Def_Development_EtaleCohomology_EtaleSheaves_LeafKumDeltaPf
import Definitions.hex_dc.hex_87.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuMapPf
import Definitions.hex_da.hex_a7.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuInjPfGlue
import Definitions.hex_2e.hex_11.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_TwLocGenPf
import Definitions.hex_66.hex_c8.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_GmSepPf
import Definitions.hex_83.hex_e3.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuSurjPowPf
import Definitions.hex_57.hex_cd.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuSurjPrimPf
import Definitions.hex_32.hex_8b.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafUnitRootPf
import Definitions.hex_b3.hex_43.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_ResMapNsmulHomotopy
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
open LateralTheory LateralTheory.E LateralTheory.E.H2CurveOrder
open LateralTheory.E.E4 LeafKumSeqPf KummerH0Surjection

theorem P2M_LateralTheory_E_H2CurveOrder_comp_nsmul__8c34a1b771c4 {K L M : Cx ℤ} {n : ℤ} (a : Cochain K L n) (b : Cochain L M 0) (q : ℕ) :
    a.comp (q • b) (add_zero n) = q • a.comp b (add_zero n) := by sorry

alias «LateralTheory».«E».«H2CurveOrder».«comp_nsmul'» := P2M_LateralTheory_E_H2CurveOrder_comp_nsmul__8c34a1b771c4
