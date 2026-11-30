-- Prove2me | Theorems.hex_29.hex_23.Thm_UpperTheory_V_W_lam_ex_free
-- name    : UpperTheory.V.W.lam_ex_free
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T12:54:51.03832+00:00
-- url     : https://prove2.me/theorems/2923d045-4f42-55b0-9ec8-a00a5e2d831c
-- title:
--   W: lam ex free
-- statement:
--   The W construction uses the lam ex free property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeilGroupCharacters/LamFree.lean#L150-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeilGroupCharacters/LamFree.lean#L150-L233

import Definitions.hex_34.hex_ce.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_Inertia
import Definitions.hex_17.hex_2e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_LamZl
import Definitions.hex_b0.hex_4d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_LamFactor
import Definitions.hex_05.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoEvLow
import Definitions.hex_da.hex_6b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoMvps
import Definitions.hex_4f.hex_3f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoRes
import Definitions.hex_ec.hex_05.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_LocallyConstantOfOpenSet
import Definitions.hex_0f.hex_c8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_LamFree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing UpperTheory.V.Alg UpperTheory.V.W

theorem UpperTheory.V.W.lam_ex_free :
    ∀ (l : ℕ) [Fact l.Prime] (F : GFrame l) (O : Type) [CommRing O] [IsLocalRing O] [IsNoetherianRing O] [IsAdicComplete (maximalIdeal O) O] [Algebra ℤ_[l] O] [Finite (ResidueField O)] [CharP (ResidueField O) l] (n : ℕ) (r : Resid F O n) (d : F.Vl → ℕ) (A : ∀ v, LocAb l (F.Gv v) (F.Iv v) (d v)), Nonempty (LamObj r) ∧ ∀ Λ : LamObj r, ∃ (e : MvPowerSeries (Σ v, Fin n × Fin (d v)) O ≃ₐ[O] Λ.Λ) (ψ₀ : ∀ v, Fin n → F.Gv v →* Oˣ), (∀ v i, r.IsPsi v i (ψ₀ v i)) ∧
      ∀ v i j (g : F.Iv v), (A v).a g = Multiplicative.ofAdd (Pi.single j 1, 0) → ((Λ.κ v i g : Λ.Λˣ) : Λ.Λ) = algebraMap O Λ.Λ (ψ₀ v i g) * (1 + e (MvPowerSeries.X ⟨v, i, j⟩)) := by sorry
