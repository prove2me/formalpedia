-- Prove2me | Theorems.hex_46.hex_d3.Thm_Formalism_MainNotions_BridgeLemma_lowest_K_type_map_of_intertwiner
-- name    : Formalism.MainNotions.BridgeLemma.lowest_K_type_map_of_intertwiner
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T18:58:01.415746+00:00
-- url     : https://prove2.me/theorems/46d3775c-85f2-5bb4-9e66-4e66bc5a95a7
-- title:
--   Bridge Lemma: lowest K type map of intertwiner
-- statement:
--   The Bridge Lemma construction uses the lowest K type map of intertwiner property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/TraceConjMulEqHilbertSchmidt.lean#L714-L726
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/TraceConjMulEqHilbertSchmidt.lean#L714-L726

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_c3.hex_8b.Def_Formalism_FlagUnipotentLattices_KappaAssemblyOf
import Definitions.hex_af.hex_b2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_TraceConjMulEqHilbertSchmidt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexOrder
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem Formalism.MainNotions.BridgeLemma.lowest_K_type_map_of_intertwiner (ε : Fin n → Bool) (lam : Fin n → ℝ) (σ₁ σ₂ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H))
    (U V : H →L[ℂ] H) (hUV : ∀ v, U (V v) = v) (hVU : ∀ v, V (U v) = v)
    (hint : ∀ g ∈ Formalism.REAL.Kset ε, ∀ v, σ₁ g (U v) = U (σ₂ g v)) (w : H) (hw : w ∈ lowKSub ε lam σ₂) :
    U w ∈ lowKSub ε lam σ₁ := by sorry
