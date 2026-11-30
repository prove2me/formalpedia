-- Prove2me | Theorems.hex_04.hex_da.Thm_GlobalTheory_ArchLen_lengths_along_flow
-- name    : GlobalTheory.ArchLen.lengths_along_flow
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:38:13.857141+00:00
-- url     : https://prove2.me/theorems/04da01ad-b17c-43a8-a89e-7c3b80a8e9ff
-- title:
--   Arch Len: lengths along flow
-- statement:
--   The Arch Len construction uses the lengths along flow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/HermFormRsmulRight.lean#L297-L328
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/HermFormRsmulRight.lean#L297-L328

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_f7.hex_94.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FramePeriodsAlongIsotropicFlowAndBlockChangeStatement
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RiemannFormFramePeriodsEqMajorantStatement
import Definitions.hex_08.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HermFormRsmulRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open scoped LaurentSeries
open scoped Classical
open GlobalTheory GlobalTheory.ArchLen
variable {E : Type} [Field E] [NumberField E]
variable [IsCMField E]
variable {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}
  {σ : c.F →+* ℂ} {r : ℕ}

theorem GlobalTheory.ArchLen.lengths_along_flow : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (σ : c.F →+* ℂ) (r : ℕ) (U : Unf Xo c σ r) (Uw : UnfWit U) (k : U.Comp) (ξ' : Fin r → E) (x x' : (U.X k).dom) (s : (U.X k).Ψ → ℂ) (Hm Hm' : Matrix (Fin Uw.g) (Fin Uw.g) ℂ), GoodEmb c σ → IsUnf U → (U.X k).IsIso ξ' → x'.1 = (U.X k).flow ξ' s x.1 → IsRiem Uw.F (Uw.ik k) (Uw.Pm k x) Hm → IsRiem Uw.F (Uw.ik k) (Uw.Pm k x') Hm' → (∀ V : Submodule ℂ (Fin Uw.g → ℂ), (∀ z ∈ V, z ∈ Submodule.span ℝ {p | ∃ v, herm (U.X k).Gm (Uw.φ k v : Fin r → E) ξ' = 0 ∧ p = Uw.Pm k x v}) → ∀ z ∈ V, hermForm Hm' z z = hermForm Hm z z) ∧ ∀ t, (Uw.φ k t : Fin r → E) = ξ' → ∀ (τ : E →+* ℂ) (τ' : (U.X k).Ψ), (τ'.1 = relab c σ τ ∨ conjEmb τ'.1 = relab c σ τ) → (hermForm Hm' (fun j => if (Uw.e j).1 = τ then Uw.Pm k x t j else 0) (fun j => if (Uw.e j).1 = τ then Uw.Pm k x t j else 0)).re ≤ ((U.X k).tt ξ' x'.1 τ')⁻¹ := by sorry
