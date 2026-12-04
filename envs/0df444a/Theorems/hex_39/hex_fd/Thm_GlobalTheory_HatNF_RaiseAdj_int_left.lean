-- Prove2me | Theorems.hex_39.hex_fd.Thm_GlobalTheory_HatNF_RaiseAdj_int_left
-- name    : GlobalTheory.HatNF.RaiseAdj.int_left
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T02:14:36.75657+00:00
-- url     : https://prove2.me/theorems/39fd9209-8c8c-5eb1-b4ef-e2f441719b03
-- title:
--   Raise Adj: int left
-- statement:
--   The Raise Adj construction uses the int left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/RadialRaisingOperatorsPointwiseAdjointPair.lean#L29-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/RadialRaisingOperatorsPointwiseAdjointPair.lean#L29-L35

import Mathlib
import Definitions.hex_8c.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Jets_SameFns
import Definitions.hex_c0.hex_22.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NormalFormActualOperatorsAlgebraicHypothesesStatement
import Definitions.hex_c6.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RadialPairConstantsPointwiseAdjointBounded
import Definitions.hex_df.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DoubleCosetOfZetaEq
import Definitions.hex_d7.hex_94.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ProjRaisingProjEqSmul
import Definitions.hex_b0.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_VanishAbstract
import Definitions.hex_f7.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PairAtTAdjCut
import Definitions.hex_e7.hex_b7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentLevelZeroEqOne
import Definitions.hex_5a.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RadialRaisingOperatorsPointwiseAdjointPair
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
open scoped ComplexConjugate InnerProductSpace ContDiff
noncomputable section
open GlobalTheory GlobalTheory.HatNF GlobalTheory.HatNF.RaiseAdj
open Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA Formalism.FourierDecayAlt.P5.HerB
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp]
  [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp]
  [FiniteDimensional ℂ Wq] {π : Q.Mx k r → (Wp →L[ℂ] Wp)} {π' : Q.Mx k r → (Wq →L[ℂ] Wq)}

theorem GlobalTheory.HatNF.RaiseAdj.int_left {μ : Measure (Mt k r)} (hμ : B.IsHaarOn (Q.Glev k r (Fin.last r)) μ) {c : Fin r → ℂ}
    (hc : c ∈ OmX r) {K : Set (Q.Mx k r)} (hKc : IsCompact K) (hKG : K ⊆ {g | 0 < Q.GGl k r z z' g})
    (Φ Ψ : Q.RadSp k r z z' π π') (hΦ : Van c K Φ) :
    Integrable (fun x : Mt k r => B.hsInner ((Φ : Q.Fn k r (Wq →L[ℂ] Wp)) c (Matrix.of x))
      ((Ψ : Q.Fn k r (Wq →L[ℂ] Wp)) c (Matrix.of x))) μ := by sorry
