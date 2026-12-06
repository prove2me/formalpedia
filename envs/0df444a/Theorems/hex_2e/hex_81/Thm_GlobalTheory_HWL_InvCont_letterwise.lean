-- Prove2me | Theorems.hex_2e.hex_81.Thm_GlobalTheory_HWL_InvCont_letterwise
-- name    : GlobalTheory.HWL.InvCont.letterwise
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:27:27.399875+00:00
-- url     : https://prove2.me/theorems/2e81bea1-f8d6-5fff-b376-cc6586a5e342
-- title:
--   Inv Cont: letterwise
-- statement:
--   The Inv Cont construction uses the letterwise property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsInvariantBasisConvergingOpenDisc.lean#L294-L341
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsInvariantBasisConvergingOpenDisc.lean#L294-L341

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_f8.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GeomSumOneAddPrime
import Definitions.hex_1b.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgHomExtOfConstantCoeffZero
import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersCompleteDVR
import Definitions.hex_4a.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvariantBasis
import Definitions.hex_8e.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicFrobeniusSystemContinuationOpenDiscStatement
import Definitions.hex_f8.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralCyclotomicChar
import Definitions.hex_1e.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormCoeAlgebraMap
import Definitions.hex_22.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvariantBasisConvergingOpenDisc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL GlobalTheory.Cyc PowerSeries
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.InvCont
variable {l : ℕ} [Fact l.Prime] {LL : FinExt l}
set_option maxHeartbeats 1000000

theorem GlobalTheory.HWL.InvCont.letterwise (s r n m m' : ℕ) [NeZero n] (hs : 1 ≤ s) (h2 : l = 2 → 2 ≤ s) {I : Type} [CommGroup I]
    (c : I → ℤ_[l]ˣ) (i₀ : I) (hu : ‖(c i₀ : ℤ_[l]) - 1‖ = (l : ℝ) ^ (-(s : ℤ))) (Q : LetA ↥(OL LL) n)
    (hQ : ∀ k, Q k = QQ l ↥(OL LL) s) (Gm : I → Matrix (Fin r) (Fin r) (LetA ↥(OL LL) n))
    (Pm Pm' : Matrix (Fin r) (Fin r) (LetA ↥(OL LL) n))
    (hmul : ∀ g h, Gm (g * h) = Gm g * (Gm h).map (letγ (act l ↥(OL LL) (c g))))
    (h0 : ∀ g i j k, constantCoeff (Gm g i j k) = if i = j then 1 else 0)
    (hP : Pm * Pm' = Q ^ m' • (1 : Matrix (Fin r) (Fin r) (LetA ↥(OL LL) n)))
    (hGP : (letγ (act l ↥(OL LL) (c i₀)) Q ^ m) • (Pm * (Gm i₀).map (letφ (phi l ↥(OL LL)))) =
      (Q ^ m) • (Gm i₀ * Pm.map (letγ (act l ↥(OL LL) (c i₀))))) :
    ∃ (U V : Matrix (Fin r) (Fin r) (LetA ↥LL.1 n)), U * V = 1 ∧
      (∀ i j k, constantCoeff (U i j k) = if i = j then 1 else 0) ∧
      (∀ i j k, Conv (logS LL ^ (m + m') * U i j k) ∧ Conv (logS LL ^ (m + m') * V i j k)) ∧
      (∀ g, (Gm g).map toLL * U.map (fun a k => act l ↥LL.1 (c g) (a k)) = U) ∧
      ∃ Cm : Matrix (Fin r) (Fin r) (ZMod n → ↥LL.1),
        Pm.map toLL * U.map (fun a k => phi l ↥LL.1 (a (k - 1))) =
          (toLL Q ^ m) • (U * Cm.map (fun c k => C (c k))) := by sorry
