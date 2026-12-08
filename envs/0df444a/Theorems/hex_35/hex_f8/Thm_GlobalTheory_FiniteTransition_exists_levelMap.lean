-- Prove2me | Theorems.hex_35.hex_f8.Thm_GlobalTheory_FiniteTransition_exists_levelMap
-- name    : GlobalTheory.FiniteTransition.exists_levelMap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T02:44:41.388046+00:00
-- url     : https://prove2.me/theorems/35f8b822-90eb-59c3-8e23-ef6fef7ad371
-- title:
--   Finite Transition: exists level Map
-- statement:
--   The Finite Transition construction uses the exists level Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/OpenImmersionCompStructureEqGeneric.lean#L25-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/OpenImmersionCompStructureEqGeneric.lean#L25-L42

import Mathlib
import Definitions.hex_0c.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmHostRootComplexEqPmSqrt
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_55.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjIsAbelianSchemeDimRigidifiedSym
import Definitions.hex_12.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_NsmulMemSmulTop
import Definitions.hex_36.hex_49.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsReducedIsNormalSchemeIsLocallyNoetherianOfSmoo
import Definitions.hex_3e.hex_82.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ModuliRepOfBase
import Definitions.hex_bc.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabMapOfBaseEq
import Definitions.hex_13.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelMapFiniteEtaleSurjective
import Definitions.hex_fd.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GenericPartDenseProOpen
import Definitions.hex_ba.hex_80.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueLiftOfDensePart
import Definitions.hex_2d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CoefficientFieldIntegersDedekindFractionField
import Definitions.hex_a6.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSemiAbelianTripleMapExtendingModelMap
import Definitions.hex_08.hex_af.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SemiAbelianHomExtendsUniquelyOverDvr
import Definitions.hex_f7.hex_51.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OpenImmersionCompStructureEqGeneric
import Theorems.hex_04.hex_c2.Thm_GlobalTheory_LevelMapField_exists_levelMap
import Theorems.hex_ad.hex_cf.Thm_GlobalTheory_LevelMap_exists_levelMap
import Theorems.hex_d7.hex_6b.Thm_GlobalTheory_UU_TowerEx_exists_levelMap
import Theorems.hex_8e.hex_d5.Thm_GlobalTheory_exists_levelMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam
open GlobalTheory.Models
open GlobalTheory GlobalTheory.FiniteTransition
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {D : Datum H}
  {l l₂ : Level H}

theorem GlobalTheory.FiniteTransition.exists_levelMap (Xo : Moduli D l) (Xo₂ : Moduli D l₂) (hd : l.Dvd l₂) :
    ∃ (r : Xo₂.X ⟶ Xo.X) (m : SABMap Xo₂.univ.t Xo.univ.t r),
      r ≫ Xo.s = Xo₂.s ≫ spMap (levelFieldIncl hd.2.2) ∧ LevComp Xo₂.univ Xo.univ r m := by sorry
