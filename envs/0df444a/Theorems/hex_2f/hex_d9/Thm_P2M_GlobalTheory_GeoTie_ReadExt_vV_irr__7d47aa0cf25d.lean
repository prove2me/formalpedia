-- Prove2me | Theorems.hex_2f.hex_d9.Thm_P2M_GlobalTheory_GeoTie_ReadExt_vV_irr__7d47aa0cf25d
-- name    : P2M_GlobalTheory_GeoTie_ReadExt_vV_irr__7d47aa0cf25d
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T23:12:59.771968+00:00
-- url     : https://prove2.me/theorems/2fd9abe4-2359-5067-afff-7fd0f868b37e
-- title:
--   P2 M Global Theory Geo Tie Read Ext v V irr  7d47aa0cf25d: P2 M Global Theory Geo Tie Read Ext v V irr  7d47aa0cf25d
-- statement:
--   The P2 M Global Theory Geo Tie Read Ext v V irr  7d47aa0cf25d construction uses the P2 M Global Theory Geo Tie Read Ext v V irr  7d47aa0cf25d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsCDVRFractionFieldReadingInCpFiniteExtension.lean#L27-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsCDVRFractionFieldReadingInCpFiniteExtension.lean#L27-L31

import Mathlib
import Definitions.hex_0e.hex_15.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NatCastMemPlaceAt
import Definitions.hex_aa.hex_d7.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HeckeValueIntegrality
import Definitions.hex_fb.hex_b1.Def_Formalism_SharpRestriction_LevelLetterCocycles_GaloisEquivariantKeyFunction
import Definitions.hex_ac.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteAndIntegral
import Definitions.hex_17.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCDVRFractionFieldReadingInCpFiniteExtension
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Pj GlobalTheory.GeoTie GlobalTheory.GoodPts
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GeoTie GlobalTheory.GeoTie.ReadExt
open Classical
variable {V K : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [Field K] [Algebra V K]
  [IsFractionRing V K]

theorem P2M_GlobalTheory_GeoTie_ReadExt_vV_irr__7d47aa0cf25d {a : V} (ha : Irreducible a) : vV V (algebraMap V K a) = 1 := by sorry

alias «GlobalTheory».«GeoTie».«ReadExt».«vV_irr'» := P2M_GlobalTheory_GeoTie_ReadExt_vV_irr__7d47aa0cf25d
