-- Prove2me | Theorems.hex_13.hex_60.Thm_Formalism_MainNotions_DIV_Proofs_uniform_size_bound_of_open_family
-- name    : Formalism.MainNotions.DIV.Proofs.uniform_size_bound_of_open_family
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:51:12.923462+00:00
-- url     : https://prove2.me/theorems/13609ab7-8670-5618-95be-475bdeffbe42
-- title:
--   Proofs: uniform size bound of open family
-- statement:
--   The Proofs construction uses the uniform size bound of open family property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/SlopeExcess/UniformSizeBoundOfOpenFamily.lean#L35-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/SlopeExcess/UniformSizeBoundOfOpenFamily.lean#L35-L56

import Mathlib
import Definitions.hex_a1.hex_3b.Def_Formalism_SharpRestriction_Divisibility_AdmissibleRank_NormDecompositionCondOfJetConsequence
import Definitions.hex_a8.hex_7b.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLbud
import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Definitions.hex_3d.hex_eb.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_UniformSizeBoundOfOpenFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Proofs
open Formalism.BasicNotions Formalism.MainNotions

theorem Formalism.MainNotions.DIV.Proofs.uniform_size_bound_of_open_family {eps : ℝ} (Fm : FamP eps) (hT : TuSize Fm) (hG : DGamSize Fm)
    (XF : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), LiftErrorLocal.Loc (Fm.D x i) (Fm.ex x hx i).nch) (C1 C2 C3 : ℝ)
    (hC : ∃ x0 : ℝ, ∀ x (hx : Fm.x1 < x), x0 ≤ x → ∀ i : Fm.Ix x,
      LiftErrorLocal.JetConsequence (Fm.D x i) (Fm.L x i) (Fm.ex x hx i).errX C1 C2 C3)
    (hB : product_first_zeroth_parts.BudF Fm)
    (hSz : ∃ Cg x0 : ℝ, 0 ≤ Cg ∧ ∀ x ≥ x0, ∀ i : Fm.Ix x,
      WeightDegreeSizes.TypePrimeSizeBound (Fm.D x i) (Fm.L x i) Fm.cX.err (max C3 0 + 2 * max weightDegreeConstant 0) Cg)
    (hD : ∃ Cd x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, WeightDegreeSizes.DiscriminantOffsetBound (Fm.D x i) (Fm.L x i) Cd)
    (hI : ∃ CI x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, WeightDegreeSizes.InertPrimeLossBound (Fm.D x i) (Fm.L x i) Fm.GK Fm.cX.err CI) :
    LocalQuadraticParts.ComplementTwoFamily Fm := by sorry
