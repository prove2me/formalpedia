-- Prove2me | Theorems.hex_08.hex_0a.Thm_P2M_GlobalTheory_ZPart_map_smul__a4eb608e9d05
-- name    : P2M_GlobalTheory_ZPart_map_smul__a4eb608e9d05
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:01:26.330291+00:00
-- url     : https://prove2.me/theorems/080a0ac3-fde6-5ddb-b62d-9d2f924868d0
-- title:
--   P2 M Global Theory ZPart map smul  a4eb608e9d05: P2 M Global Theory ZPart map smul  a4eb608e9d05
-- statement:
--   The P2 M Global Theory ZPart map smul  a4eb608e9d05 construction uses the P2 M Global Theory ZPart map smul  a4eb608e9d05 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/InZhIffKillsAdapted.lean#L70-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/InZhIffKillsAdapted.lean#L70-L73

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_13.hex_08.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_InZhGeoInjStable
import Definitions.hex_8c.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_InZhIffKillsAdapted
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
set_option autoImplicit false
open GlobalTheory GlobalTheory.ZPart
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {Λ : GenLat E n} {N ℓ : ℕ} (A : Adapt Λ N ℓ)

theorem P2M_GlobalTheory_ZPart_map_smul__a4eb608e9d05 (c : ℕ) (a : Matrix (Fin n) (Fin n) (𝓞 E)) :
    ((c : 𝓞 E) • a).map (algebraMap (𝓞 E) E) = (c : E) • a.map (algebraMap (𝓞 E) E) := by sorry

alias «GlobalTheory».«ZPart».«map_smul'» := P2M_GlobalTheory_ZPart_map_smul__a4eb608e9d05
