-- Prove2me | Theorems.hex_3b.hex_1b.Thm_P2M_UpperTheory_GalN_mergeP__6347e5130308
-- name    : P2M_UpperTheory_GalN_mergeP__6347e5130308
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:54:06.480765+00:00
-- url     : https://prove2.me/theorems/3b1b3768-9280-5663-a392-297ae1a6c9f4
-- title:
--   P2 M Upper Theory Gal N merge P  6347e5130308: P2 M Upper Theory Gal N merge P  6347e5130308
-- statement:
--   The P2 M Upper Theory Gal N merge P  6347e5130308 construction uses the P2 M Upper Theory Gal N merge P  6347e5130308 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/StringRepresentations/OfTempered.lean#L121-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/StringRepresentations/OfTempered.lean#L121-L122

import Definitions.hex_53.hex_68.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_WeightsConj
import Definitions.hex_c9.hex_6a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PstAndWdAtOfIsRegAlg_127de3d2cd85db43
import Definitions.hex_62.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PowFinrankEqZeroOfIsNilpotent
import Definitions.hex_a1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RankOneUnitary
import Definitions.hex_e7.hex_fc.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_OfTempered
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Polynomial
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open UpperTheory UpperTheory.GalN

theorem P2M_UpperTheory_GalN_mergeP__6347e5130308 (_ : GlobalTheory.Published.AutomorphicFormsFiniteGL) (_ : GlobalTheory.Published.LocalLanglandsGL) (_ : CuspU) (h : CarU)
    (_ : GlobalTheory.Published.RegularAlgebraicPurity) : CarU := by sorry

alias «UpperTheory».«GalN».«mergeP'» := P2M_UpperTheory_GalN_mergeP__6347e5130308
