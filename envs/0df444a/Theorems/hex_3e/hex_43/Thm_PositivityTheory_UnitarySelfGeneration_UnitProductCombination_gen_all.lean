-- Prove2me | Theorems.hex_3e.hex_43.Thm_PositivityTheory_UnitarySelfGeneration_UnitProductCombination_gen_all
-- name    : PositivityTheory.UnitarySelfGeneration.UnitProductCombination.gen_all
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:38:00.614126+00:00
-- url     : https://prove2.me/theorems/3e434c95-3385-5683-8ef8-53ae247a1a95
-- title:
--   Unit Product Combination: gen all
-- statement:
--   The Unit Product Combination construction uses the gen all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/ValFUnitNeZero.lean#L114-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/ValFUnitNeZero.lean#L114-L135

import Mathlib
import Definitions.hex_cd.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsClosedImmersionOfCoordinateDivisibility
import Definitions.hex_c2.hex_85.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_ValFUnitNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.ZH GlobalTheory.ZH.RatModel
open PositivityTheory PositivityTheory.UnitarySelfGeneration PositivityTheory.UnitarySelfGeneration.UnitProductCombination

theorem PositivityTheory.UnitarySelfGeneration.UnitProductCombination.gen_all {K V Ω : Type} [Field K] [NumberField K] [AddCommGroup V] [Module K V] [Module (𝓞 K) V]
    [IsScalarTower (𝓞 K) K V] [Field Ω] [Algebra K Ω] (M : RatModel (𝓞 K) Ω) (H : LB M.Z) (hH : H.IsLB)
    (ev : V →ₗ[K] Ω) (W : Submodule (𝓞 K) V) (s : W → H.Sec)
    (hr : ∀ (w w' : W) i, (H.U i : Set M.Z).Nonempty →
      ev w * valF M.pt (H.U i) ((s w').f i) = ev w' * valF M.pt (H.U i) ((s w).f i))
    (hb : ⨆ w, nonzeroLocus (s w) = ⊤) (hev : ev ≠ 0) (hW : Submodule.span K (W : Set V) = ⊤)
    {n : ℕ} (gw : Fin n → W) (hg : Submodule.span (𝓞 K) (Set.range fun k => (gw k : V)) = W) :
    ∃ e : H.ι → Ω, M.GenTriv H e ∧ (∀ w : W, M.HasVal e (s w) (ev w)) ∧ ⨆ k, nonzeroLocus (s (gw k)) = ⊤ ∧
      M.HasDiv fun k => ev (gw k) := by sorry
