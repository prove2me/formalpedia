-- Prove2me | Theorems.hex_48.hex_2b.Thm_UpperTheory_Gal_TP_Skew_lineEx
-- name    : UpperTheory.Gal.TP.Skew.lineEx
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:22:06.011935+00:00
-- url     : https://prove2.me/theorems/482b2cf5-7c36-5311-bb43-b56182c3d59e
-- title:
--   Skew: line Ex
-- statement:
--   The Skew construction uses the line Ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/CartanIdeles/LineEx.lean#L19-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/CartanIdeles/LineEx.lean#L19-L64

import Mathlib
import Definitions.hex_a3.hex_e1.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_CartanIdeles_SpacesExOf
import Definitions.hex_62.hex_6c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_CartanIdeles_LineEx
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped nonZeroDivisors Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GroundTheory.Global GroundTheory.Global.IdeleGroup
open UpperTheory.Gal.TP.Skew

theorem UpperTheory.Gal.TP.Skew.lineEx :
    UpperTheory.Gal.TP.Skew.OrdAut → UpperTheory.Gal.TP.Skew.OrdLine → UpperTheory.Gal.TP.Skew.MemOrd → UpperTheory.Gal.TP.Skew.MemDual → UpperTheory.Gal.TP.Skew.LineEx := by sorry
