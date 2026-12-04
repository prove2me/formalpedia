-- Prove2me | Theorems.hex_16.hex_01.Thm_GlobalTheory_HWL_InvCont_letter_formal
-- name    : GlobalTheory.HWL.InvCont.letter_formal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T02:14:33.212394+00:00
-- url     : https://prove2.me/theorems/16019159-c297-56f5-9493-6730e51338ac
-- title:
--   Inv Cont: letter formal
-- statement:
--   The Inv Cont construction uses the letter formal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsInvariantBasisConvergingOpenDisc.lean#L176-L226
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsInvariantBasisConvergingOpenDisc.lean#L176-L226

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
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
variable {O L : Type} [CommRing O] [Field L] [Algebra ℤ_[l] O] [Algebra ℤ_[l] L] [Algebra O L]
  [IsScalarTower ℤ_[l] O L]

theorem GlobalTheory.HWL.InvCont.letter_formal (s r n m m' : ℕ) (hs : 1 ≤ s) (hl : (l : L) ≠ 0) {I : Type} (c : I → ℤ_[l])
    (i₀ : I) (G : I → ZMod n → Matrix (Fin r) (Fin r) (PowerSeries O))
    (Pm Pm' : ZMod n → Matrix (Fin r) (Fin r) (PowerSeries O))
    (hG0 : ∀ g k, (G g k).map constantCoeff = 1)
    (hc : ∀ g k, G i₀ k * (G g k).map (act l _ (c i₀)) = G g k * (G i₀ k).map (act l _ (c g)))
    (hP : ∀ k, Pm k * Pm' k = QQ l O s ^ m' • (1 : Matrix (Fin r) (Fin r) (PowerSeries O)))
    (hGP : ∀ k, act l _ (c i₀) (QQ l O s) ^ m • (Pm k * (G i₀ (k - 1)).map (phi l _)) =
      QQ l O s ^ m • (G i₀ k * (Pm k).map (act l _ (c i₀))))
    (U V : ZMod n → Matrix (Fin r) (Fin r) (PowerSeries L)) (hUV : ∀ k, U k * V k = 1)
    (hU0 : ∀ k, (U k).map constantCoeff = 1)
    (hGU : ∀ k, (G i₀ k).map (PowerSeries.map (algebraMap O L)) * (U k).map (act l L (c i₀)) = U k)
    (hU : ∀ k (b : Fin r → PowerSeries L), ((G i₀ k).map (PowerSeries.map (algebraMap O L))).mulVec
      (fun i => act l L (c i₀) (b i)) = b → b = (U k).mulVec fun i => C (constantCoeff (b i))) :
    (∀ g k, (G g k).map (PowerSeries.map (algebraMap O L)) * (U k).map (act l _ (c g)) = U k) ∧
      ∃ A B : ZMod n → Matrix (Fin r) (Fin r) L, (∀ k,
        (Pm k).map (PowerSeries.map (algebraMap O L)) * (U (k - 1)).map (phi l _) =
          QQ l L s ^ m • (U k * (A k).map C)) ∧
        (∀ k, QQ l L s ^ (m + m') • U k = (QQ l O s ^ m' • Pm k).map (PowerSeries.map (algebraMap O L)) *
          (U (k - 1)).map (phi l L) * (B k).map C) ∧
        ∀ k, QQ l L s ^ (m + m') • (V k).transpose =
          (QQ l O s ^ (m + m) • (Pm' k).transpose).map (PowerSeries.map (algebraMap O L)) *
          (V (k - 1)).transpose.map (phi l L) * (A k).transpose.map C := by sorry
