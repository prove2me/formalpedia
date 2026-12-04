-- Prove2me | Theorems.hex_2f.hex_58.Thm_P2M_GlobalTheory_ProjSpace_vPlus__app_formOn_eq_zero_iff_ec049f05a678
-- name    : P2M_GlobalTheory_ProjSpace_vPlus__app_formOn_eq_zero_iff_ec049f05a678
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T09:42:53.031926+00:00
-- url     : https://prove2.me/theorems/2f581e7f-62dd-5f79-8ad3-7f06f03000c8
-- title:
--   P2 M Global Theory Proj Space v Plus  app form On eq zero iff ec049f05a678: P2 M Global Theory Proj Space v Plus  app form On eq zero iff ec049f05a678
-- statement:
--   The P2 M Global Theory Proj Space v Plus  app form On eq zero iff ec049f05a678 construction uses the P2 M Global Theory Proj Space v Plus  app form On eq zero iff ec049f05a678 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/IsProjOverCompOfIsClosedImmersion.lean#L438-L461
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/IsProjOverCompOfIsClosedImmersion.lean#L438-L461

import Mathlib
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_35.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsIsGenOfUniqueFactorizationMonoid
import Definitions.hex_e4.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_AwayLiftCompFromZeroRingHom
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_60.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverOfIsPullback
import Definitions.hex_72.hex_af.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsClosedImmersionSigmaDesc
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi (LB)
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap PSpace resG IsProjOver)
open GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.ProjFrac
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.ProjSpace
variable {R : Type} [CommRing R] {N : ℕ} {A B : Type} [CommRing A] [CommRing B] {Y Z : Scheme.{0}}
variable (I : HomogeneousIdeal (grading R N))

theorem P2M_GlobalTheory_ProjSpace_vPlus__app_formOn_eq_zero_iff_ec049f05a678 (i : Fin (N + 1)) {n : ℕ} {f : MvPolynomial (Fin (N + 1)) R}
    (hf : f.IsHomogeneous n) :
    ((vPlusι I).app (chart R N i)).hom (formOn (chart R N i) i le_rfl n f hf) = 0 ↔ ∃ m, X i ^ m * f ∈ I := by sorry

alias «GlobalTheory».«ProjSpace».«vPlusι_app_formOn_eq_zero_iff» := P2M_GlobalTheory_ProjSpace_vPlus__app_formOn_eq_zero_iff_ec049f05a678
