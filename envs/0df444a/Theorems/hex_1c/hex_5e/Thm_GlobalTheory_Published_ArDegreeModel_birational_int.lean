-- Prove2me | Theorems.hex_1c.hex_5e.Thm_GlobalTheory_Published_ArDegreeModel_birational_int
-- name    : GlobalTheory.Published.ArDegreeModel.birational_int
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:17:13.8872+00:00
-- url     : https://prove2.me/theorems/1c5e878b-1e0a-5818-b0f6-9a1804e1d2af
-- title:
--   Ar Degree Model: birational int
-- statement:
--   The Ar Degree Model construction uses the birational int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/ChernDegreePoint.lean#L15-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/ChernDegreePoint.lean#L15-L20

import Mathlib
import Definitions.hex_16.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ArBirational_e57ed7bed4c64c7a
import Definitions.hex_95.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemSmallSecTrivShift
import Definitions.hex_f5.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenericPointAsIdeal
import Definitions.hex_85.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqGenericPoint
import Definitions.hex_52.hex_1f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ChernDegreePoint_f11e9be2d82b1ae3
import Theorems.hex_04.hex_a9.Thm_GlobalTheory_TwistTop_Refines_pull
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.ArDegreeModel

theorem GlobalTheory.Published.ArDegreeModel.birational_int (t : ℝ) : IsArithVar (𝟙 (Sp ℤ)) 0 ∧ ((⊤ : (Sp ℤ).Opens) : Set (Sp ℤ)).Nonempty ∧
    IsIso (𝟙 (Sp ℤ) ∣_ ⊤) ∧ (ArithBase.trivShift t).IsSelfInter t ∧
    ((ArithBase.trivShift t).pull (𝟙 _) (Category.id_comp _)).IsSelfInter t := by sorry
