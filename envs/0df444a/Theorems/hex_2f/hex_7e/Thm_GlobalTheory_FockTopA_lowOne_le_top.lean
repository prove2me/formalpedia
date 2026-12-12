-- Prove2me | Theorems.hex_2f.hex_7e.Thm_GlobalTheory_FockTopA_lowOne_le_top
-- name    : GlobalTheory.FockTopA.lowOne_le_top
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T19:25:53.814216+00:00
-- url     : https://prove2.me/theorems/2f7e6564-59ea-5843-9f33-c6cb31802f04
-- title:
--   Fock Top A: low One le top
-- statement:
--   The Fock Top A construction uses the low One le top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigurationAGlobalZetaIdentity.lean#L102-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigurationAGlobalZetaIdentity.lean#L102-L175

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndLineInf
import Definitions.hex_5d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEqISupFockDeg
import Definitions.hex_eb.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OffPartLe
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchOperatorCompactUnitaryWStatement
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_56.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdaptedFrame
import Definitions.hex_0f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKernelReal
import Definitions.hex_97.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBMatchedThetaLocal
import Definitions.hex_9b.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowIrreducibleEigenspaceSup
import Definitions.hex_69.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigurationAGlobalZetaIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
open GlobalTheory.RealLift Formalism.BasicNotions.TH GlobalTheory.FockBridge GlobalTheory.FockBottom
open GlobalTheory GlobalTheory.FockTopA
open MvPolynomial

theorem GlobalTheory.FockTopA.lowOne_le_top {P Q R S : ℕ} (x : ℚ) (k k' : ℕ) (hk : x - cPair R S = k) (hk' : x + cPair R S = k')
    (r : Fin R) (s : Fin S) : GlobalTheory.KFixIrr.lowOne P Q R S x (P * k + Q * k') ≤ ⨆ n : ℕ × ℕ,
      Module.End.eigenspace (fockAct2 P Q R S (Eab (.inl r) (.inl r))) (((P : ℂ) - Q) / 2 + k - n.1) ⊓
      Module.End.eigenspace (fockAct2 P Q R S (Eab (.inr s) (.inr s))) (-(((P : ℂ) - Q) / 2) + k' - n.2) := by sorry
