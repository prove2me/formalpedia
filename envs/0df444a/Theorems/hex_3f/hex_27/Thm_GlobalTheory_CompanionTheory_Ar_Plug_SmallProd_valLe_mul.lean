-- Prove2me | Theorems.hex_3f.hex_27.Thm_GlobalTheory_CompanionTheory_Ar_Plug_SmallProd_valLe_mul
-- name    : GlobalTheory.CompanionTheory.Ar.Plug.SmallProd.valLe_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T08:14:32.621718+00:00
-- url     : https://prove2.me/theorems/3f27093d-0f94-5639-92ee-68b9aa9d48d4
-- title:
--   Small Prod: val Le mul
-- statement:
--   The Small Prod construction uses the val Le mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ModelSmallSectionsMul.lean#L217-L251
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ModelSmallSectionsMul.lean#L217-L251

import Mathlib
import Definitions.hex_63.hex_41.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ModelSmall
import Definitions.hex_34.hex_d0.Def_Development_AutomorphicSpectrum_Statements_TowerExistence_GoodTowerExistsX
import Definitions.hex_cb.hex_cb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_VolumeInputs
import Definitions.hex_4e.hex_0f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_OverLaUnique
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_a1.hex_43.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ModelSmallSectionsMul
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec GlobalTheory.CompanionTheory.Ar.Plug
attribute [-instance] GlobalTheory.CompHt.fintypePsi
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Plug GlobalTheory.CompanionTheory.Ar.Plug.SmallProd
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Small
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem GlobalTheory.CompanionTheory.Ar.Plug.SmallProd.valLe_mul (y : (Σ k, ι k) → Ω) (hb : Birational y) (hr : IsRelevant (mCoordIdeal y))
    (hp : (mCoordIdeal y).IsPrime) (a b : K → ℤ) (s t : Ω) {A B : ((Σ k, ι k) → ℂ) → ℝ} {w w' : MRing ι}
    (hw : IsFormOff (mCoordIdeal y) w) (hw' : IsFormOff (mCoordIdeal y) w')
    (hA : ∀ z ∈ mcPts (mCoordIdeal y), 0 ≤ A z)
    (hs : ∀ z ∈ mcPts (mCoordIdeal y), aeval z w ≠ 0 → ValLe y a s z (A z))
    (ht : ∀ z ∈ mcPts (mCoordIdeal y), aeval z w' ≠ 0 → ValLe y b t z (B z)) :
    ∃ W : MRing ι, IsFormOff (mCoordIdeal y) W ∧ ∀ z ∈ mcPts (mCoordIdeal y), aeval z W ≠ 0 →
      ValLe y (a + b) (s * t) z (A z * B z) := by sorry
