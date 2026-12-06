-- Prove2me | Theorems.hex_33.hex_4b.Thm_UpperTheory_Gal_Gen_ratFin_pf
-- name    : UpperTheory.Gal.Gen.ratFin_pf
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T19:19:49.430919+00:00
-- url     : https://prove2.me/theorems/334b05d3-e37e-58bd-9188-0daaaf2ff012
-- title:
--   Gen: rat Fin pf
-- statement:
--   The Gen construction uses the rat Fin pf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SeparatingAlgebras/RatFin.lean#L8-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SeparatingAlgebras/RatFin.lean#L8-L45

import Definitions.hex_ac.hex_70.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SeparatingAlgebras_StGlob
import Definitions.hex_5c.hex_fa.Def_GroundTheory_AutomorphicForms_AdelicGLn
import Definitions.hex_9a.hex_14.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SeparatingAlgebras_RatFin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
open GlobalTheory.GalCut GlobalTheory.UnitaryBC GlobalTheory.Cong GlobalTheory.DefU
open MeasureTheory GroundTheory.Automorphic.Spherical UpperTheory.Gal.Gen

theorem UpperTheory.Gal.Gen.ratFin_pf :
    UpperTheory.Gal.Gen.RatFin := by sorry
