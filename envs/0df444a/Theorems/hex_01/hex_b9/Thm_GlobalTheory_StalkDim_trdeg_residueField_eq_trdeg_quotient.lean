-- Prove2me | Theorems.hex_01.hex_b9.Thm_GlobalTheory_StalkDim_trdeg_residueField_eq_trdeg_quotient
-- name    : GlobalTheory.StalkDim.trdeg_residueField_eq_trdeg_quotient
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-17T23:20:04.972486+00:00
-- url     : https://prove2.me/theorems/01b99f84-8838-54d4-b11d-1d9204e75ebf
-- title:
--   Stalk Dim: trdeg residue Field eq trdeg quotient
-- statement:
--   The Stalk Dim construction uses the trdeg residue Field eq trdeg quotient property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TrdegResidueFieldOfIsOpenImmersion.lean#L14-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TrdegResidueFieldOfIsOpenImmersion.lean#L14-L22

import Mathlib
import Definitions.hex_8f.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SpecializesGenericImage
import Definitions.hex_c4.hex_2a.Def_Formalism_LocalToGlobal_ProjectiveLattices_KapTrdegPf
import Definitions.hex_69.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsIsOpenImmersionIsStandardSmoothOfRelativeD
import Definitions.hex_31.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RingKrullDimQuotientAddOneOfMemMinimalPrimesSup
import Definitions.hex_a3.hex_30.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsAlgebraicIndependentGenericPoint
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_ad.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsMonoFamNontrivial
import Definitions.hex_3d.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrdegResidueFieldOfIsOpenImmersion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open GlobalTheory GlobalTheory.StalkDim

theorem GlobalTheory.StalkDim.trdeg_residueField_eq_trdeg_quotient (K A : Type) [Field K] [CommRing A] [Algebra K A] (p : Ideal A)
    [p.IsPrime] : Algebra.trdeg K p.ResidueField = Algebra.trdeg K (A ⧸ p) := by sorry
