-- Prove2me | Theorems.hex_41.hex_b8.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_kType_transport
-- name    : Formalism.MainNotions.LowestKTypeMultiplicity.kType_transport
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:38:44.279624+00:00
-- url     : https://prove2.me/theorems/41b8ae94-3498-45f0-b914-ce9217f3faf8
-- title:
--   Lowest KType Multiplicity: k Type transport
-- statement:
--   The Lowest KType Multiplicity construction uses the k Type transport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LowestKTypeMultiplicity.lean#L2527-L2579
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LowestKTypeMultiplicity.lean#L2527-L2579

import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_23.hex_0b.Def_Formalism_FormalDegreeBessel_FinalDS
import Definitions.hex_e4.hex_89.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactHaarRightInvariantInst
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_f9.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LowestKTypeMultiplicity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped InnerProductSpace
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LowestKTypeMultiplicity
open Formalism.QuantumDeterminants Formalism.MainNotions.S
variable {n : ℕ} {ε : Fin n → Bool} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem Formalism.MainNotions.LowestKTypeMultiplicity.kType_transport {σ σ' : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} (A A' : H →L[ℂ] H)
    (hAA : ∀ x, A' (A x) = x) (hA'A : ∀ x, A (A' x) = x)
    (hσ' : ∀ g ∈ Formalism.REAL.Kset ε, ∀ x, σ' g x = A' (σ g (A x))) {μ : Fin n → ℝ} {S : Submodule ℂ H}
    (h : IsKTypeOf ε σ μ S) : IsKTypeOf ε σ' μ (S.map (A' : H →ₗ[ℂ] H)) := by sorry
