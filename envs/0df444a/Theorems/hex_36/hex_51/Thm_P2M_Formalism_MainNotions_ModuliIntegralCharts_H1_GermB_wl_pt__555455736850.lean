-- Prove2me | Theorems.hex_36.hex_51.Thm_P2M_Formalism_MainNotions_ModuliIntegralCharts_H1_GermB_wl_pt__555455736850
-- name    : P2M_Formalism_MainNotions_ModuliIntegralCharts_H1_GermB_wl_pt__555455736850
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:34:36.303208+00:00
-- url     : https://prove2.me/theorems/365123a5-bb46-5288-878d-ca6ff9556946
-- title:
--   P2 M Formalism Main Notions Moduli Integral Charts H1 Germ B wl pt  555455736850: P2 M Formalism Main Notions Moduli Integral Charts H1 Germ B wl pt  555455736850
-- statement:
--   The P2 M Formalism Main Notions Moduli Integral Charts H1 Germ B wl pt  555455736850 construction uses the P2 M Formalism Main Notions Moduli Integral Charts H1 Germ B wl pt  555455736850 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/GermBPf.lean#L124-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/GermBPf.lean#L124-L134

import Definitions.hex_52.hex_41.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermBPrim
import Definitions.hex_11.hex_b1.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermBPf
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
open Formalism Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.GermB
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1.GermD
open Formalism.MainNotions.ModuliIntegralCharts.H1.GermFun
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X0 : Scheme.{0}} {t : SAB H X0}
variable {S : Type} [CommRing S] {x0 : Sp S ⟶ X0} {d : ℕ} {x : ∀ m, jOG x0 d m 1 ⟶ t.G}
variable {F : Fin d → MvPowerSeries (Fin 2 × Fin d) S} {act : 𝓞 E → Fin d → MvPowerSeries (Fin 1 × Fin d) S}
  {κ : Type} [Fintype κ] {tg : κ → (Sp (DualNumber S) ⟶ t.G.left)} {uvec : κ → Fin d → S}

theorem P2M_Formalism_MainNotions_ModuliIntegralCharts_H1_GermB_wl_pt__555455736850 {T : Over X0} (a b : T ⟶ t.G) (c : 𝓞 E) (I : ULift.{0} (Finset (Fin 2))) :
    (lift a b).left ≫ cφG t ![fst t.G t.G ≫ t.act.act c, snd t.G t.G] I =
      (psum t.G ![a ≫ t.act.act c, b] I.down).left := by sorry

alias «Formalism».«MainNotions».«ModuliIntegralCharts».«H1».«GermB».«wl_pt'» := P2M_Formalism_MainNotions_ModuliIntegralCharts_H1_GermB_wl_pt__555455736850
