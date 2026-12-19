-- Prove2me | Theorems.hex_32.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_HodgeExists_exists_hodgeCpt_flag
-- name    : GlobalTheory.CompanionTheory.Ar.HodgeExists.exists_hodgeCpt_flag
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:29:58.486012+00:00
-- url     : https://prove2.me/theorems/32394a54-ea99-5576-a0a4-c264177d3437
-- title:
--   Hodge Exists: exists hodge Cpt flag
-- statement:
--   The Hodge Exists construction uses the exists hodge Cpt flag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/IsPrimitiveRootOfLevel.lean#L101-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/IsPrimitiveRootOfLevel.lean#L101-L142

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_a5.hex_7b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenWeil
import Definitions.hex_91.hex_69.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptGoodReductionDegreeStatement
import Definitions.hex_1f.hex_46.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptProjectiveModelStatement
import Definitions.hex_b7.hex_07.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptLabelBasesStatement
import Definitions.hex_4c.hex_09.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LevelCoverStHoldsStatement
import Definitions.hex_41.hex_19.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsPrimitiveRootOfLevel
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HodgeExists

theorem GlobalTheory.CompanionTheory.Ar.HodgeExists.exists_hodgeCpt_flag : Out.WeilSt → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Geo.Tor.Level H) (Xo : Moduli D l) (c : Coeff l) (Y : Model Xo c (algebraMap (𝓞 c.F) c.F)) (S : Finset ℕ) (R : ℕ → ℕ) (e₀ : Y.X), e₀ ∈ genericPoints Y.X → (∀ p ∈ S, p.Prime) → (∀ p : ℕ, p.Prime → (p : ℤ) ∣ NumberField.discr E → p ∈ S) → (∀ p ∈ S, 4 ≤ R p) → ∃ (Ω : Type) (_ : Field Ω) (_ : CharZero Ω) (K : Type) (_ : Fintype K) (J : K → Type) (_ : ∀ k, Fintype (J k)) (y : (Σ k, J k) → Ω) (𝔐 : HodgeCpt Y S y) (Fl : 𝔐.Flag) (xdeg : CMType H × Fin (D.p + D.q) → K → ℤ) (e : CMType H × Fin (D.p + D.q) → Ω), 𝔐.f (GlobalTheory.CompanionTheory.Ar.genPt 𝔐.ξ) = e₀ ∧ 𝔐.R = R ∧ (∀ p ∈ S, HT.HTFree 𝔐 p) ∧ Fl.RootLines xdeg e ∧ ∀ s, (𝔐.dR s).IsFlagVBOn Set.univ (Fl.b s) := by sorry
