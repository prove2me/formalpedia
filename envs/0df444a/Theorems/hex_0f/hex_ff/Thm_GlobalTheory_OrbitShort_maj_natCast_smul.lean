-- Prove2me | Theorems.hex_0f.hex_ff.Thm_GlobalTheory_OrbitShort_maj_natCast_smul
-- name    : GlobalTheory.OrbitShort.maj_natCast_smul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T18:16:20.620161+00:00
-- url     : https://prove2.me/theorems/0fff312c-c903-5616-808d-c1191b6a7b72
-- title:
--   Orbit Short: maj nat Cast smul
-- statement:
--   The Orbit Short construction uses the maj nat Cast smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HolomorphicFrameOrbitIsotropicVectorShort.lean#L112-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HolomorphicFrameOrbitIsotropicVectorShort.lean#L112-L121

import Mathlib
import Definitions.hex_9b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegersAlt
import Definitions.hex_af.hex_47.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MajorantHarnackHolomorphicHalfPlaneStatement
import Definitions.hex_59.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MajLactRmul
import Definitions.hex_5e.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MajPos
import Definitions.hex_03.hex_a8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_ModerateCoefficientPositivity
import Definitions.hex_58.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HolomorphicFrameOrbitIsotropicVectorShort
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ShFam GlobalTheory.ShFam.BdArc Filter Topology
open ReciprocityTheory.ChartRestriction.G.FD (Data Frame Bor rmul lact mat col dmin Wt)
open GlobalTheory GlobalTheory.OrbitShort
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ} (X : Data E N)
open ReciprocityTheory.ChartRestriction.G.FD

theorem GlobalTheory.OrbitShort.maj_natCast_smul (x : Frame X.Ψ N) (τ : X.Ψ) (k : ℕ) (v : Fin N → ℂ) :
    X.maj x τ ((k : ℂ) • v) = (k : ℝ) ^ 2 * X.maj x τ v := by sorry
