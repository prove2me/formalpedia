-- Prove2me | Theorems.hex_09.hex_4d.Thm_P2M_GlobalTheory_LieVB_isIso_dualIm__a1221778debf
-- name    : P2M_GlobalTheory_LieVB_isIso_dualIm__a1221778debf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:26:45.103756+00:00
-- url     : https://prove2.me/theorems/094dd2f2-043f-5302-a5b5-38b39120e017
-- title:
--   P2 M Global Theory Lie VB is Iso dual Im  a1221778debf: P2 M Global Theory Lie VB is Iso dual Im  a1221778debf
-- statement:
--   The P2 M Global Theory Lie VB is Iso dual Im  a1221778debf construction uses the P2 M Global Theory Lie VB is Iso dual Im  a1221778debf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsIsoQuotToImOmegaLieOfSplit.lean#L349-L354
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsIsoQuotToImOmegaLieOfSplit.lean#L349-L354

import Mathlib
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_77.hex_0c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_AlWellDefSt
import Definitions.hex_7d.hex_76.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_PowObjGeometricallyConnected
import Definitions.hex_e7.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomBaseChangeBijectiveOfLeNilradical
import Definitions.hex_28.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LocallyOfFinitePresentationDiagMap
import Definitions.hex_2c.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToBidualDualMapEigenImageInclusion
import Definitions.hex_95.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsIsoQuotToImOmegaLieOfSplit
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_3e.hex_47.Thm_GlobalTheory_ProjSpace_resG_appLE
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits MonoidalCategory
  CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LB (resG_resG resG_self)
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul app_resM)
open GlobalTheory.QCoh (IsFiniteQC pullbackSections)
open GlobalTheory.DualPull (adj adj_app pull_ext appLE_resG resG_appLE theta toCut ofCut cutEquiv)
open GlobalTheory.VB GlobalTheory.Conormal
open GlobalTheory GlobalTheory.LieVB
variable {S S' : Scheme.{0}}
variable {O : Type} [CommRing O] {F : S.Modules} (ρ : O →+* End F) (σ : O →+* Γ(S, ⊤)) {g r : ℕ}

theorem P2M_GlobalTheory_LieVB_isIso_dualIm__a1221778debf (h : IsVB F g) (h' : IsVB (eigenIm (dualAct ρ) σ) r) :
    IsIso (dualImι ρ σ) := by sorry

alias «GlobalTheory».«LieVB».«isIso_dualImι» := P2M_GlobalTheory_LieVB_isIso_dualIm__a1221778debf
