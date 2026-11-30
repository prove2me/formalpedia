-- Prove2me | Theorems.hex_07.hex_86.Thm_GlobalTheory_Mem_LevDual_sigR_int
-- name    : GlobalTheory.Mem.LevDual.sigR_int
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T07:58:38.631593+00:00
-- url     : https://prove2.me/theorems/07860d74-f3ca-4932-b732-e2386ef0e8d1
-- title:
--   Lev Dual: sig R int
-- statement:
--   The Lev Dual construction uses the sig R int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnitaryCarryDual.lean#L16-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnitaryCarryDual.lean#L16-L34

import Mathlib
import Definitions.hex_62.hex_ff.Def_Formalism_LocalRingCardinality_DataLevel
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_ed.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryCarryDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.UG Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.LevDual
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
local notation "𝔸" => FiniteAdeleRing (𝓞 F) F

theorem GlobalTheory.Mem.LevDual.sigR_int (σ : E →ₐ[F] E) (x : E ⊗[F] 𝔸)
    (hx : x ∈ tensInt (F := F) 𝔸 (intOE E) (intAd F)) :
    sigR σ 𝔸 x ∈ tensInt (F := F) 𝔸 (intOE E) (intAd F) := by sorry
