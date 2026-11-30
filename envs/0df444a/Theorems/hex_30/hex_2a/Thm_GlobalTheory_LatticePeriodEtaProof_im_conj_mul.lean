-- Prove2me | Theorems.hex_30.hex_2a.Thm_GlobalTheory_LatticePeriodEtaProof_im_conj_mul
-- name    : GlobalTheory.LatticePeriodEtaProof.im_conj_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:27:51.463152+00:00
-- url     : https://prove2.me/theorems/302ac1f3-30de-5f54-bd2a-f53d5f2379b7
-- title:
--   Lattice Period Eta Proof: im conj mul
-- statement:
--   The Lattice Period Eta Proof construction uses the im conj mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LatticeDiscriminantEqWeierstrassDiscr.lean#L29-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LatticeDiscriminantEqWeierstrassDiscr.lean#L29-L34

import Mathlib
import Definitions.hex_04.hex_0a.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_IsDiscriminantTwelfthRootOfIdealLattice
import Definitions.hex_95.hex_36.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_EpsteinZeta_Jacobi
import Definitions.hex_cf.hex_fc.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_PeriodLatticeAgreement
import Definitions.hex_19.hex_85.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LatticeDiscriminantEqWeierstrassDiscr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LatticePeriodEtaProof
open Formalism.MainNotions.TaylorLogMetric GlobalTheory.IndefiniteRowSideFullHecke.PeriodLatticeAgreement
open scoped UpperHalfPlane

theorem GlobalTheory.LatticePeriodEtaProof.im_conj_mul (ω τ : ℂ) (m n m' n' : ℤ) :
    ((starRingEnd ℂ) (ω * ((m : ℂ) + (n : ℂ) * τ)) * (ω * ((m' : ℂ) + (n' : ℂ) * τ))).im =
      ‖ω‖ ^ 2 * τ.im * ((m * n' - n * m' : ℤ) : ℝ) := by sorry
