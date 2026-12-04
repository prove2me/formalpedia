-- Prove2me | Theorems.hex_40.hex_ce.Thm_GlobalTheory_AdelicScalar_smoothVec_rep
-- name    : GlobalTheory.AdelicScalar.smoothVec_rep
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:00:28.020265+00:00
-- url     : https://prove2.me/theorems/40ced2a5-c38c-5b58-9924-6d846ee03f85
-- title:
--   Adelic Scalar: smooth Vec rep
-- statement:
--   The Adelic Scalar construction uses the smooth Vec rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralEqClassSumOfHom.lean#L309-L329
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralEqClassSumOfHom.lean#L309-L329

import Mathlib
import Definitions.hex_9f.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InnerProductFormula
import Definitions.hex_30.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaIntegrandIntegrable
import Definitions.hex_73.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpqLocallyCompactGroup
import Definitions.hex_52.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LamLowNumericalEnd
import Definitions.hex_32.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralFundamentalDomainEqSum
import Definitions.hex_1e.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SummableAbsNormInvSq
import Definitions.hex_8e.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpNegLeNormTprodOneSubInv
import Definitions.hex_89.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsLogInvOneSubLeTwoMulAbs
import Definitions.hex_37.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToNatFloorLe
import Definitions.hex_98.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultRealElt
import Definitions.hex_c8.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjFrameMemUH
import Definitions.hex_09.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VolEqIndexMulMass
import Definitions.hex_c4.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralEqClassSumOfHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult
open scoped TensorProduct InnerProductSpace
open GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues
open GlobalTheory GlobalTheory.AdelicScalar
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open Formalism.QuantumDeterminants
variable {n : ℕ} {G : Matrix (Fin n) (Fin n) ℂ}

theorem GlobalTheory.AdelicScalar.smoothVec_rep {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
    (hG : IsUnit G) (hπ : ∀ a ∈ UH G, ∀ b ∈ UH G, ∀ w, π (a * b) w = π a (π b w)) {w : H}
    (hw : SmoothVec {X | Xᴴ * G + G * X = 0} π w) {g : Matrix (Fin n) (Fin n) ℂ} (hg : g ∈ UH G) :
    SmoothVec {X | Xᴴ * G + G * X = 0} π (π g w) := by sorry
