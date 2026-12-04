-- Prove2me | Theorems.hex_28.hex_71.Thm_GlobalTheory_FrameComplement_exists_basis
-- name    : GlobalTheory.FrameComplement.exists_basis
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T08:12:37.434003+00:00
-- url     : https://prove2.me/theorems/2871dbe6-1a66-590a-a0d4-2861eb1ab707
-- title:
--   Frame Complement: exists basis
-- statement:
--   The Frame Complement construction uses the exists basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HasSignatureFromBlocks.lean#L115-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HasSignatureFromBlocks.lean#L115-L151

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_22.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ChainMatrices
import Definitions.hex_27.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_PosIndexMapEqCardOfCongrDiagonal
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_c6.hex_96.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasSignatureFromBlocks
import Theorems.hex_55.hex_01.Thm_GlobalTheory_FockBasisMatrix_exists_basis
import Theorems.hex_e4.hex_07.Thm_GlobalTheory_QuadNormBase_exists_basis

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FrameComplement
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem GlobalTheory.FrameComplement.exists_basis (X Y : Formalism.BasicNotions.HSpace E) (ι : X.V →ₗ[E] Y.V) (hι : X.IsIsomEmb Y ι) {c : ℕ}
    (hc : Y.rank = X.rank + c) :
    ∃ b : Fin c → Y.V, (∀ i x, Y.hT (ι x) (b i) = 0) ∧
      LinearIndependent E (Sum.elim (fun a => ι (X.frame a)) b) := by sorry
