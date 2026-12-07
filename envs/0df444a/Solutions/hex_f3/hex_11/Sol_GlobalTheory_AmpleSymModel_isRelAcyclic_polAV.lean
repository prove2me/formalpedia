-- Prove2me | solution 1 for GlobalTheory.AmpleSymModel.isRelAcyclic_polAV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T19:33:23.776484+00:00
-- url     : https://prove2.me/submissions/052a05e3-d3bc-412c-99f0-e6558ac9c218

import Mathlib
import Definitions.hex_db.hex_d0.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_AmpleVanishingSym
import Definitions.hex_64.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IffAmpleVanishing_932a67836d85ffee
import Definitions.hex_32.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsLeNatCastNeZero
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_c8.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_IsRelAcyclicPolAVBase
import Theorems.hex_eb.hex_75.Thm_GlobalTheory_AmpleSymModel_isRelAcyclic_pw
import Theorems.hex_45.hex_1b.Thm_GlobalTheory_AbLaw_pw_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CxForm (IsRelAcyclic)
open GlobalTheory GlobalTheory.AbLaw GlobalTheory.RelAcyclicAmple
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AmpleSymModel
namespace GlobalTheory.AmpleSymModel
theorem _root_.solution (K : Type) [Field K] [IsAlgClosed K] (P : Out.PolAV (Sp K)) :
    IsRelAcyclic P.A.hom P.A.hom P.L := by
  have h := isRelAcyclic_pw K P 1 le_rfl
  rwa [AbLaw.pw_one] at h
end GlobalTheory.AmpleSymModel
