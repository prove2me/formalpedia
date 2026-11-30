-- Prove2me | Theorems.hex_1d.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen_ratio
-- name    : ReciprocityTheory.ChartRestriction.G.Geo.Tor.exists_gen_ratio
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T23:56:53.768506+00:00
-- url     : https://prove2.me/theorems/1d10e504-b0f7-4e2a-97df-03b539738598
-- title:
--   Tor: exists gen ratio
-- statement:
--   The Tor construction uses the exists gen ratio property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/ExtVHom.lean#L129-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/ExtVHom.lean#L129-L185

import Definitions.hex_17.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExtVPf
import Definitions.hex_ce.hex_b7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PullCub
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_7f.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExtVHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Semi
variable {X A K₀ : Scheme.{0}} {L₁ : LB X} {L₂ : LB X} {L₀ : LB K₀}

theorem ReciprocityTheory.ChartRestriction.G.Geo.Tor.exists_gen_ratio {Xp : Scheme.{0}} {L₂' : LB Xp} (ψ : X ⟶ Xp) (F₁ : K₀ ⟶ X) (F₂ : K₀ ⟶ Xp)
    (ι : A ⟶ K₀) (jA : A ⟶ X) (h₁ : ι ≫ F₁ = jA) (h₂ : ι ≫ F₂ = jA ≫ ψ) (hL₀ : L₀.IsLB) (hL₁ : L₁.IsLB)
    (hL₂ : L₂'.IsLB)
    (w₁ : LB.Iso L₀ (L₁.pull F₁)) (w₂ : LB.Iso L₀ (L₂'.pull F₂)) (p₁ : PGen w₁) (p₂ : PGen w₂) :
    ∃ r : LB.Gen ((LB.div (L₂'.pull ψ) L₁).pull jA),
      ∀ (Z : Scheme.{0}) (f : Z ⟶ A) (z : Z) (j : L₂'.ι) (k : L₁.ι) (k₂ : L₀.ι), ψ (jA (f z)) ∈ L₂'.U j →
        jA (f z) ∈ L₁.U k → ι (f z) ∈ L₀.U k₂ →
        gm f z _ (r.s (fun _ => ((fun _ => j), k))) = gw w₂ (f ≫ ι) z j k₂ * (gw w₁ (f ≫ ι) z k k₂)⁻¹ := by sorry
