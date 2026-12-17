-- Prove2me | Theorems.hex_11.hex_93.Thm_UpperTheory_Gal_Int_Core_oneUs_holds
-- name    : UpperTheory.Gal.Int.Core.oneUs_holds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:51:31.938849+00:00
-- url     : https://prove2.me/theorems/1193801d-7398-5cb2-b1fa-62792a843248
-- title:
--   Core: one Us holds
-- statement:
--   The Core construction uses the one Us holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/IntegralStructures/CrystallineDescent/OneUsHolds.lean#L90-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/IntegralStructures/CrystallineDescent/OneUsHolds.lean#L90-L191

import Mathlib
import Definitions.hex_1f.hex_1d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_CrystallineDescent_PatchOneAlt
import Definitions.hex_cd.hex_24.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsNormMemOfUnderEq
import Definitions.hex_ee.hex_02.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_CrystallineDescent_OneUsHolds
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Polynomial
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.GalCut GlobalTheory.UnitaryBC GlobalTheory.Cong GlobalTheory.CongL GlobalTheory.RealGal
open UpperTheory.V.Af (FrobEig algSat RepIso)
open UpperTheory.V.Af.Bc (res)
open UpperTheory.Gal.Int.Core

theorem UpperTheory.Gal.Int.Core.oneUs_holds :
    OneUs := by sorry
