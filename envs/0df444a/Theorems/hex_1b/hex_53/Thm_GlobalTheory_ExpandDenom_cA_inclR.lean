-- Prove2me | Theorems.hex_1b.hex_53.Thm_GlobalTheory_ExpandDenom_cA_inclR
-- name    : GlobalTheory.ExpandDenom.cA_inclR
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:01:25.433143+00:00
-- url     : https://prove2.me/theorems/1b530fae-3988-55e6-a202-26ba4f1cb57f
-- title:
--   Expand Denom: c A incl R
-- statement:
--   The Expand Denom construction uses the c A incl R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvalMapExistsScalarFactor.lean#L30-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvalMapExistsScalarFactor.lean#L30-L31

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ec.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzFinitePureTensors
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_8f.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTransformRationalTranslateQuasiInvariant
import Definitions.hex_43.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharacterNontrivialAtPlaces
import Definitions.hex_0a.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneHermitianIdealCoprime
import Definitions.hex_f3.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerFixesScaledLatticeStatement
import Definitions.hex_c1.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceDualUniformDenominatorStatement
import Definitions.hex_06.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvalMapExistsScalarFactor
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
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.ExpandDenom
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ExpandDenom.cA_inclR (e : E) : cA σ (inclR (F := F) (AF F) e) = inclR (F := F) (AF F) (σ e) := by sorry
