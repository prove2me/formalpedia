-- Prove2me | Theorems.hex_00.hex_d4.Thm_UpperTheory_V_Fr_thick
-- name    : UpperTheory.V.Fr.thick
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T15:02:08.214125+00:00
-- url     : https://prove2.me/theorems/00d44de0-0a86-5fb9-887d-e85f075febff
-- title:
--   Fr: thick
-- statement:
--   The Fr construction uses the thick property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/ThickOfDer.lean#L224-L255
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/ThickOfDer.lean#L224-L255

import Definitions.hex_f0.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_Integral
import Definitions.hex_f4.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_Imports
import Definitions.hex_65.hex_c2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_LocRho
import Mathlib.RingTheory.MvPowerSeries.Derivative
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Definitions.hex_34.hex_3c.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SpanOfVariable
import Definitions.hex_fa.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_ThickOfDer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.Fr

theorem UpperTheory.V.Fr.thick :
    ∀ {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsCoef l O] {F : Frame l (ResidueField O)} {C₀ : ℕ}, F.Ok C₀ → ∀ S : Space O F 3, ∀ (x : Ideal S.A) (L : S.Loc x), ∀ (E : L.EPres) (M : Matrix (Fin E.g) (Fin E.g) (MvPowerSeries (Fin E.a ⊕ Fin E.g) L.O')), E.Go = M *ᵥ (fun j => MvPowerSeries.X (.inr j)) → ∀ P : Ideal L.R, P.IsPrime → L.ρ.TE P → E.p M.det ∈ P → Thick L.ρ P := by sorry
