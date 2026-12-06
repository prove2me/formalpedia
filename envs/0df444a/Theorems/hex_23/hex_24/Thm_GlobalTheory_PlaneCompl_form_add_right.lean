-- Prove2me | Theorems.hex_23.hex_24.Thm_GlobalTheory_PlaneCompl_form_add_right
-- name    : GlobalTheory.PlaneCompl.form_add_right
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:30:50.143019+00:00
-- url     : https://prove2.me/theorems/2324ae44-0854-5dfc-a0b5-06c7a3c082b6
-- title:
--   Plane Compl: form add right
-- statement:
--   The Plane Compl construction uses the form add right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewPlaneGramOfComplement.lean#L26-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewPlaneGramOfComplement.lean#L26-L29

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_13.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewHermitianSelfDualLatticeHyperbolicPlaneSplit
import Definitions.hex_79.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfDualSkewHermitianLatticeSplitsHyperbolicPlanStatement
import Definitions.hex_cb.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLatticeSublatticePullbackAlongEmbeddingStatement
import Definitions.hex_ec.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrthogonalComplementHyperbolicPlaneLatticeSelfDuStatement
import Definitions.hex_ad.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasHermitianSignatureHyperbolicPlaneOrthComplemeStatement
import Definitions.hex_fe.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCartanInvolutionHermitianSignatureStatement
import Definitions.hex_fd.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicPlaneComplementIdeal
import Definitions.hex_2a.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewPlaneGramOfComplement
import Theorems.hex_d8.hex_2c.Thm_GlobalTheory_PlaneSkewDual_form_add_right
import Theorems.hex_9b.hex_8f.Thm_GlobalTheory_PlaneSkewSplit_form_add_right
import Theorems.hex_a5.hex_30.Thm_GlobalTheory_SgSpan_form_add_right
import Theorems.hex_cb.hex_69.Thm_GlobalTheory_SplitUnitary_form_add_right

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
open GlobalTheory GlobalTheory.PlaneCompl
open GlobalTheory.PlaneSkew
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n m : ℕ}

theorem GlobalTheory.PlaneCompl.form_add_right (J : Matrix (Fin n) (Fin n) E) (a b c : Fin n → E) :
    form σ J a (b + c) = form σ J a b + form σ J a c := by sorry
