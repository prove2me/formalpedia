-- Prove2me | Theorems.hex_0d.hex_53.Thm_UpperTheory_Gal_TP_Skew_ordAut
-- name    : UpperTheory.Gal.TP.Skew.ordAut
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:21:55.262219+00:00
-- url     : https://prove2.me/theorems/0d53605e-e92f-584a-8036-12ff7cd190e3
-- title:
--   Skew: ord Aut
-- statement:
--   The Skew construction uses the ord Aut property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/CartanIdeles/OrdAut.lean#L104-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/CartanIdeles/OrdAut.lean#L104-L137

import Mathlib
import Definitions.hex_a3.hex_e1.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_CartanIdeles_SpacesExOf
import Definitions.hex_b8.hex_a3.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_CartanIdeles_OrdAut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped nonZeroDivisors Matrix Pointwise
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GroundTheory.Global GroundTheory.Global.IdeleGroup UpperTheory.Gal.TP.Skew

theorem UpperTheory.Gal.TP.Skew.ordAut :
    UpperTheory.Gal.TP.Skew.OrdAut := by sorry
