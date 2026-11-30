-- Prove2me | Theorems.hex_30.hex_49.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_PtHt_FrameVal_values_core
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.PtHt.FrameVal.values_core
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T14:49:26.77046+00:00
-- url     : https://prove2.me/theorems/3049b81a-3c5f-5919-b71e-a500acf97a4c
-- title:
--   Frame Val: values core
-- statement:
--   The Frame Val construction uses the values core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ValuesOfFrame.lean#L239-L315
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ValuesOfFrame.lean#L239-L315

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
import Definitions.hex_da.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsValues
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_d4.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackEquivalence
import Definitions.hex_b4.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFiniteBaseChangeStatement
import Definitions.hex_9c.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptAwayFromPrimesStatement
import Definitions.hex_31.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValuesOfFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.PtHt
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.PtHt GlobalTheory.CompanionTheory.Ar.Cusp.PtHt.FrameVal
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Tor.Level H}
  {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β₀ : O →+* c.F} {Y : Model Xo c β₀} {S : Finset ℕ}
  {Ω : Type} [Field Ω] {K : Type} [Fintype K] {J : K → Type} {y : (Σ k, J k) → Ω}

theorem GlobalTheory.CompanionTheory.Ar.Cusp.PtHt.FrameVal.values_core (𝔐 : HodgeCpt Y S y) {L : Type} [Field L] (z : Sp L ⟶ 𝔐.X) (tK : SAB H (Sp L))
    (mp : SABMap tK 𝔐.t z) {V : Type} [AddCommGroup V] [Module L V] (MV : LieModel tK.G (𝟙 (Sp L)) V)
    (ρ : 𝓞 E →+* Module.End L V) (σ : CMType H ⊕ CMType H → (𝓞 E →+* L)) (hσ : Function.Injective σ)
    (hact : MV.IsActOf tK.act.act ρ) (hlab : 𝔐.LabVal z id σ)
    (hlat : 𝔐.M.lat ⟨centre z, 𝔐.all _⟩ = ⨆ s, 𝔐.dR s ⟨centre z, 𝔐.all _⟩)
    (lab : CMType H ⊕ CMType H) {m : ℕ} (s : Fin m → 𝔐.Li) (hfr : (𝔐.dR lab).IsFrameAt s ⟨centre z, 𝔐.all _⟩) :
    ∃ sL : Fin m → V, (∀ k, ∃ v : epsAt z ⟶ 𝔐.t.G, 𝔐.M.ValAt z (s k) v ∧ (MV.pt (sL k)).left ≫ mp.φ = v.left) ∧
      LinearIndependent L sL ∧ Submodule.span L (Set.range sL) = eigSp ρ (σ lab) := by sorry
