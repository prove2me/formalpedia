-- Prove2me | Theorems.hex_28.hex_d2.Thm_UpperTheory_Gal_Spc_sepConj
-- name    : UpperTheory.Gal.Spc.sepConj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:19:58.381314+00:00
-- url     : https://prove2.me/theorems/28d29b49-40c6-5be9-af16-e0980ad4081e
-- title:
--   Spc: sep Conj
-- statement:
--   The Spc construction uses the sep Conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ScalarCommutation/SepConj.lean#L83-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ScalarCommutation/SepConj.lean#L83-L100

import Mathlib
import Definitions.hex_e7.hex_99.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ScalarCommutation_ExistsIdempotentHeckeOperatorWithRegularSupportAlt
import Definitions.hex_08.hex_c0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ScalarCommutation_SepConj
import Theorems.hex_6b.hex_b7.Thm_Formalism_UG_Final_SplitPts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep
open GlobalTheory.SplitPts (conjE)

theorem UpperTheory.Gal.Spc.sepConj :
    UpperTheory.Gal.Spc.SepConj := by sorry
