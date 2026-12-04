-- Prove2me | Theorems.hex_41.hex_83.Thm_Formalism_FourierDecayAlt_P_CutBP_PolTop_op_cut_dec
-- name    : Formalism.FourierDecayAlt.P.CutBP.PolTop.op_cut_dec
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T15:43:05.061595+00:00
-- url     : https://prove2.me/theorems/41833556-4a33-5cc7-b9af-2b8432bc976b
-- title:
--   Pol Top: op cut dec
-- statement:
--   The Pol Top construction uses the op cut dec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFIdPolTop.lean#L157-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFIdPolTop.lean#L157-L186

import Definitions.hex_90.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFIdPol
import Definitions.hex_99.hex_bf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFIdPolTop
import Theorems.hex_ea.hex_69.Thm_NFOne_nf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP.PolTop
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Filter Topology MeasureTheory
open scoped ComplexConjugate
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Formalism.FourierDecayAlt.P.CutBP.PolTop.op_cut_dec {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
    [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
    (Bs : B.RealPlaceData k r Wp Wq) {nf : ℕ} (fib : Fin nf → B.Mat k r → C6.EndH Wp Wq)
    (hfib : ∀ j, C6.FibBound Bs (fib j)) {o κ : ℕ} {Dop : B.DiffOp k r Wp Wq} (hIn : C6.InDDPlus Bs fib ∅ o κ Dop)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (G : B.Mat k r → (Wq →L[ℂ] Wp)) (A' c : ℝ), B.CCle A' o G c → B.CkOn ⊤ (B.GV k r) G →
      (∀ x, Gf k r Bs.z Bs.z' x < ε₀ → G x = 0) →
      ContinuousOn (B.opApply Dop G) (B.GPos Bs) ∧
      ∀ g ∈ B.GPos Bs, ‖B.opApply Dop G g‖ ≤ K * c * B.gN g ^ (-(A' - ((κ : ℝ) + 3 * ((r : ℝ) + 1) * o))) := by sorry
