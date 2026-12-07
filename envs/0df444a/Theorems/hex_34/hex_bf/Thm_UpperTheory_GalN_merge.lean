-- Prove2me | Theorems.hex_34.hex_bf.Thm_UpperTheory_GalN_merge
-- name    : UpperTheory.GalN.merge
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:55:52.261671+00:00
-- url     : https://prove2.me/theorems/34bf994c-67cf-5952-85df-24d566cd3cdb
-- title:
--   Gal N: merge
-- statement:
--   The Gal N construction uses the merge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/StringRepresentations/OfTempered.lean#L94-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/StringRepresentations/OfTempered.lean#L94-L115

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

theorem UpperTheory.GalN.merge (hF : GlobalTheory.Published.AutomorphicFormsFiniteGL) (hL : GlobalTheory.Published.LocalLanglandsGL)
    (hG : GlobalTheory.Published.GaloisRepOfPolarizedCuspidal) (hC : GlobalTheory.GalOfCusp.LocalGlobalAboveL) : CarU := by sorry
