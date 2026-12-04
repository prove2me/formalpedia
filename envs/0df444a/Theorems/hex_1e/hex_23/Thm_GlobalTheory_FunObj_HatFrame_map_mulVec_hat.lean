-- Prove2me | Theorems.hex_1e.hex_23.Thm_GlobalTheory_FunObj_HatFrame_map_mulVec_hat
-- name    : GlobalTheory.FunObj.HatFrame.map_mulVec_hat
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T06:25:09.991619+00:00
-- url     : https://prove2.me/theorems/1e23e059-9518-5a86-ae93-ff98331e8f02
-- title:
--   Hat Frame: map mul Vec hat
-- statement:
--   The Hat Frame construction uses the map mul Vec hat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemHatMxHomLatIff.lean#L51-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemHatMxHomLatIff.lean#L51-L62

import Mathlib
import Definitions.hex_a8.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGivenStageEqOne
import Definitions.hex_cb.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPoint
import Definitions.hex_a0.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemHatMxHomLatIff
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.HatFrame
open Matrix TensorProduct NumberField IsDedekindDomain Formalism.UG Formalism.UG.P Formalism.L2.DIV GlobalTheory.NormSum.AdLattice
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {m n : ℕ}
local notation "𝒜" => E ⊗[F] FiniteAdeleRing (𝓞 F) F
local notation "𝒮" => Formalism.L2.Herm.intAf F E
local notation "ι" => inclE (F := F) (E := E) (FiniteAdeleRing (𝓞 F) F)

theorem GlobalTheory.FunObj.HatFrame.map_mulVec_hat {Λ : Submodule (𝓞 E) (Fin n → E)} {Λ' : Submodule (𝓞 E) (Fin m → E)}
    {x : Matrix (Fin m) (Fin n) E} (hx : ∀ y ∈ Λ, x *ᵥ y ∈ Λ') {u : Fin n → 𝒜}
    (hu : u ∈ Formalism.L2.Herm.hatL (F := F) Λ) : (x.map ι) *ᵥ u ∈ Formalism.L2.Herm.hatL (F := F) Λ' := by sorry
