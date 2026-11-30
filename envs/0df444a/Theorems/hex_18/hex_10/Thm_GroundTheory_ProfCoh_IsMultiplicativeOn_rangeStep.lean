-- Prove2me | Theorems.hex_18.hex_10.Thm_GroundTheory_ProfCoh_IsMultiplicativeOn_rangeStep
-- name    : GroundTheory.ProfCoh.IsMultiplicativeOn.rangeStep
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:07:51.752751+00:00
-- url     : https://prove2.me/theorems/1810c9b5-fe7b-55d0-97cf-fbf1967564de
-- title:
--   Is Multiplicative On: range Step
-- statement:
--   The Is Multiplicative On construction uses the range Step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalEulerCharacteristic/ApplySubrepresentationCongr.lean#L27-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalEulerCharacteristic/ApplySubrepresentationCongr.lean#L27-L36

import Mathlib
import Definitions.hex_d8.hex_61.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_MainCoind
import Definitions.hex_d6.hex_54.Def_GroundTheory_ProfiniteCohomology_GlobalEulerCharacteristic_PowDefs
import Definitions.hex_d5.hex_b4.Def_GroundTheory_ProfiniteCohomology_GlobalEulerCharacteristic_ApplySubrepresentationCongr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory
universe u w
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] {R : Type w} [CommMonoid R]
open GroundTheory.ProfCoh.IsMultiplicativeOn
variable {P : ℕ → Prop} {χ : (A : Rep.{u} k G) → [IsDiscreteRep A] → R}

theorem GroundTheory.ProfCoh.IsMultiplicativeOn.rangeStep (hχ : IsMultiplicativeOn P χ) (hPdvd : ∀ m n, m ∣ n → P n → P m)
    {A : Rep.{u} k G} [IsDiscreteRep A] [Finite A] (T : Module.End k A)
    (hT : ∀ g : G, Commute T (A.ρ g)) (D : Submodule k A) (hD : ∀ g : G, D ≤ D.comap (A.ρ g))
    (hA : P (Nat.card A)) :
    χ (Rep.subrepresentation A D hD) =
      χ (Rep.subrepresentation A _ (inf_ker_le_comap T hT D hD)) *
        χ (Rep.subrepresentation A _ (map_le_comap T hT D hD)) := by sorry
