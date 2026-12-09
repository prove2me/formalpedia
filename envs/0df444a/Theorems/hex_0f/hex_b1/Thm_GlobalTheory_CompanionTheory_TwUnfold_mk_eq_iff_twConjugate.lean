-- Prove2me | Theorems.hex_0f.hex_b1.Thm_GlobalTheory_CompanionTheory_TwUnfold_mk_eq_iff_twConjugate
-- name    : GlobalTheory.CompanionTheory.TwUnfold.mk_eq_iff_twConjugate
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-09T18:02:42.619802+00:00
-- url     : https://prove2.me/theorems/0fb1cf5b-d57b-58c0-9f12-3db9729e8ca6
-- title:
--   Tw Unfold: mk eq iff tw Conjugate
-- statement:
--   The Tw Unfold construction uses the mk eq iff tw Conjugate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DiscreteTopologyProdMap.lean#L16-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DiscreteTopologyProdMap.lean#L16-L35

import Mathlib
import Definitions.hex_8f.hex_67.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_QuotIntegralZero
import Definitions.hex_39.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteTwConjOfIsTest
import Definitions.hex_44.hex_35.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsFundamentalDomainRangeProdMap
import Definitions.hex_ce.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralKernelNeTop
import Definitions.hex_50.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BlockMahlerBound
import Definitions.hex_d8.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DiscreteTopologyProdMap
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Function
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4
open scoped Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TwUnfold

theorem GlobalTheory.CompanionTheory.TwUnfold.mk_eq_iff_twConjugate {R : Type*} [Group R] (θ : Monoid.End R) (c : Quot (TwConjugate θ)) (d : R) :
    Quot.mk _ d = c ↔ TwConjugate θ (Quot.out c) d := by sorry
