-- Prove2me | Theorems.hex_12.hex_d3.Thm_LateralTheory_E_E4_CurveCut_CoverPf_krullDim_eq_one
-- name    : LateralTheory.E.E4.CurveCut.CoverPf.krullDim_eq_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:35:18.200214+00:00
-- url     : https://prove2.me/theorems/12d3a134-f1b8-53cd-96da-730f7be149e2
-- title:
--   Cover Pf: krull Dim eq one
-- statement:
--   The Cover Pf construction uses the krull Dim eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ProperLineCovers/CoverPf.lean#L106-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ProperLineCovers/CoverPf.lean#L106-L148

import Definitions.hex_06.hex_14.Def_Development_EtaleCohomology_EtaleSheaves_LeafCurveCut
import Definitions.hex_f7.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDomainAndIsIntegrallyClosedAtPrimeOfSmoothOfCo
import Definitions.hex_a5.hex_67.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsNeZeroIsStandardSmoothOfRelativeDimension
import Definitions.hex_3e.hex_a4.Def_Development_EtaleCohomology_EtaleSheaves_ProperLineCovers_CoverPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.E4 LateralTheory.E.E4.CurveCut LateralTheory.E.E4.CurveCut.CoverPf
open LateralTheory.E.E4

theorem LateralTheory.E.E4.CurveCut.CoverPf.krullDim_eq_one {Ω : Type} [Field Ω] {C : Scheme.{0}} (c : C ⟶ Sp Ω) (hc : IsCurve c)
    (W : C.Opens) (hW : IsAffineOpen W) (hWn : (W : Set C).Nonempty) :
    ringKrullDim Γ(C, W) = ((1 : ℕ) : WithBot ℕ∞) := by sorry
