-- Prove2me | Theorems.hex_36.hex_96.Thm_GlobalTheory_NoFixedFock_sa_of_acts
-- name    : GlobalTheory.NoFixedFock.sa_of_acts
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:13:16.191613+00:00
-- url     : https://prove2.me/theorems/369607d6-fc0c-571c-bba8-0971eeb2eb24
-- title:
--   No Fixed Fock: sa of acts
-- statement:
--   The No Fixed Fock construction uses the sa of acts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AnisotropicThetaLiftRestriction.lean#L31-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AnisotropicThetaLiftRestriction.lean#L31-L39

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnisotropicGoodModelDescent
import Definitions.hex_1d.hex_12.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsArchimedeanMatricesTriple
import Definitions.hex_4f.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsOneParameterInUnitaryArchimedeanMaxCompact
import Definitions.hex_f1.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchActionReadingsCompatible
import Definitions.hex_fa.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionVanishingStatement
import Definitions.hex_53.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorPlaceActionInjectiveStatement
import Definitions.hex_7c.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnisotropicThetaLiftRestriction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
open GlobalTheory GlobalTheory.NoFixedFock
open Formalism.BasicNotions.TH GlobalTheory.RealLift
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.NoFixedFock.sa_of_acts {κ : Type} [Fintype κ] {T : ((κ → AF F) → ℂ) → (κ → AF F) → ℂ} {f f₁ : SInf F κ}
    (h : Acts (evI F) T f f₁) : SA T f f₁ := by sorry
