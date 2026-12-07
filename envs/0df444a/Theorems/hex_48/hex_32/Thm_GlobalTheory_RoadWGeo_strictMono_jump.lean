-- Prove2me | Theorems.hex_48.hex_32.Thm_GlobalTheory_RoadWGeo_strictMono_jump
-- name    : GlobalTheory.RoadWGeo.strictMono_jump
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:31:30.098671+00:00
-- url     : https://prove2.me/theorems/483268bc-01a4-5b47-bbae-c445bf72e7ee
-- title:
--   Road WGeo: strict Mono jump
-- statement:
--   The Road WGeo construction uses the strict Mono jump property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/DivisionOfDeterminantCharacter.lean#L61-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/DivisionOfDeterminantCharacter.lean#L61-L66

import Mathlib
import Definitions.hex_96.hex_59.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RowStarCoreAtUOfRowStarCoreU
import Definitions.hex_81.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenTyL
import Definitions.hex_0b.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_CuspFormLimitTwoPlaces
import Definitions.hex_bf.hex_57.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DivisionOfDeterminantCharacter
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.GalCut GlobalTheory.UnitaryBC GlobalTheory.Cong GlobalTheory.RoadW GlobalTheory.CongL Polynomial
open GlobalTheory GlobalTheory.RoadWGeo

theorem GlobalTheory.RoadWGeo.strictMono_jump {a : ℕ} (lam : DomWeight a) : StrictMono fun k : Fin a => ((k : ℕ) : ℤ) - lam.w k := by sorry
