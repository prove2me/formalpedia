-- Prove2me | Theorems.hex_2d.hex_3d.Thm_GlobalTheory_Mum_fstG_comm_thick
-- name    : GlobalTheory.Mum.fstG_comm_thick
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T03:16:26.246557+00:00
-- url     : https://prove2.me/theorems/2d3d3bdd-1b73-5382-a15c-3bf98bc1dfae
-- title:
--   Mum: fst G comm thick
-- statement:
--   The Mum construction uses the fst G comm thick property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThickeningEqOfGenericSectionRatios.lean#L23-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThickeningEqOfGenericSectionRatios.lean#L23-L28

import Mathlib
import Definitions.hex_48.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalEnd
import Definitions.hex_de.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecRatioEqRefl
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_69.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FstGenericAppInjective
import Definitions.hex_39.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecRatioAppRestrict
import Definitions.hex_22.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalEndSecCoNonzeroLift
import Definitions.hex_1c.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemBasicOpenOfSectionRatioEqBasePointStatement
import Definitions.hex_66.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedGroupMorphismsAgreeOfSectionRatiosStatement
import Definitions.hex_6a.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiAbelianThickeningHomEqOfEqOnOpenStatement
import Definitions.hex_d9.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThickeningEqOfGenericSectionRatios
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_de.hex_65.Thm_GlobalTheory_KS_AdjDlog_thick
import Theorems.hex_17.hex_8c.Thm_GlobalTheory_KS_InvHom_thick
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
open GlobalTheory GlobalTheory.Mum

theorem GlobalTheory.Mum.fstG_comm_thick (R : Type) [CommRing R] (I : Ideal R) (e : ℕ) (G : Over (Sp R)) (g : G ⟶ G) :
    ((Over.pullback (thick R I e)).map g).left ≫ (fstG I e G).left = (fstG I e G).left ≫ g.left := by sorry
