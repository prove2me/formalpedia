-- Prove2me | Theorems.hex_0d.hex_a4.Thm_Formalism_MainNotions_G_symbolGeneratorData_md_comp_gen
-- name    : Formalism.MainNotions.G.symbolGeneratorData.md_comp_gen
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:41:51.858255+00:00
-- url     : https://prove2.me/theorems/0da44b5e-2318-4391-8f6c-9e827ed883c4
-- title:
--   symbol Generator Data: md comp gen
-- statement:
--   The symbol Generator Data construction uses the md comp gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/MdWeightMapDomain.lean#L169-L216
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/MdWeightMapDomain.lean#L169-L216

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Definitions.hex_4c.hex_54.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_MdWeightMapDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
variable {O : Type} [CommRing O] [IsDomain O] {n' r K : ℕ} [NeZero n'] [NeZero r] [NeZero K] (F : Frames n' r) (j : ℤ)

theorem Formalism.MainNotions.G.symbolGeneratorData.md_comp_gen (m : ℤ) (th : ℤ → ℝ) (D : Fin (Mj F j) → ℕ) {ζ : MvPolynomial (Fin (Mj F j) × Fin (r + K)) O}
    (hζ : ζ ∈ Submodule.span O (GenM (O := O) (K := K) F j m th)) :
    weightedHomogeneousComponent letterWeight D ζ ∈ Submodule.span O (MGenM (O := O) (K := K) F j m th D) := by sorry
