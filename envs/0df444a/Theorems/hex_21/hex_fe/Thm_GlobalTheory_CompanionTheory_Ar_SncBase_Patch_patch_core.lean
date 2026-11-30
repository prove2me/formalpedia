-- Prove2me | Theorems.hex_21.hex_fe.Thm_GlobalTheory_CompanionTheory_Ar_SncBase_Patch_patch_core
-- name    : GlobalTheory.CompanionTheory.Ar.SncBase.Patch.patch_core
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:00:15.837287+00:00
-- url     : https://prove2.me/theorems/21fe32c6-cdfd-572a-b799-5d2295876275
-- title:
--   Patch: patch core
-- statement:
--   The Patch construction uses the patch core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SncPatchAtEachComponent.lean#L195-L274
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SncPatchAtEachComponent.lean#L195-L274

import Mathlib
import Definitions.hex_9b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsSncPatchRat
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_34.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SncChartOfSmoothCoords
import Definitions.hex_b8.hex_76.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIsLocalRingIsFractionRingStalk
import Definitions.hex_77.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SncPatchAtEachComponent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SncBase
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SncBase GlobalTheory.CompanionTheory.Ar.SncBase.Patch
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]

theorem GlobalTheory.CompanionTheory.Ar.SncBase.Patch.patch_core {F : Type} [Field F] [NumberField F] {W : Scheme.{0}} (sW : W ⟶ Sp F) (e : ℕ) (T : Set W)
    [CharZero Ω] (ξ : Sp Ω ⟶ W) (hξ : IsCptGen ξ) (hsm : SmoothOfRelativeDimension e sW)
    (hreg : ∀ p q : Cpt ξ, regAt ξ p = regAt ξ q → p = q) {V : W.Opens} (hV : IsAffineOpen V)
    (z : Fin e → Γ(W, V)) (k : ℕ) (hk : k ≤ e) (hz : ReciprocityTheory.ChartRestriction.G.Geo.ResK.IsCoords sW V z)
    (hT : (V : Set W) ∩ T = {y | y ∈ V ∧ ∃ i : Fin e, (i : ℕ) < k ∧ y ∉ W.basicOpen (z i)})
    (g : Γ(W, V)) (hη : genPt ξ ∈ W.basicOpen g) (hinj : Function.Injective (ev ξ _ hη))
    (p' : Cpt ξ) (hp : p'.1 ∈ W.basicOpen g) :
    ∃ (A : Subalgebra ℚ Ω) (z : Fin e → A) (n : ℕ) (q : Ideal A),
      IsSncPatch (Set.range (regAt ξ)) (regAt ξ '' {p | p.1 ∈ T}) e A z n ∧ q.IsPrime ∧
        IsLocAt A q (regAt ξ p') := by sorry
