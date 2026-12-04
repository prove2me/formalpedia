-- Prove2me | Theorems.hex_1e.hex_10.Thm_GlobalTheory_ThetaValueCont_exists_normal_fibre
-- name    : GlobalTheory.ThetaValueCont.exists_normal_fibre
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:03:39.114447+00:00
-- url     : https://prove2.me/theorems/1e10195c-52e3-5899-89c9-1e523fa4315b
-- title:
--   Theta Value Cont: exists normal fibre
-- statement:
--   The Theta Value Cont construction uses the exists normal fibre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/ExistsNormalOfWeil.lean#L170-L253
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/ExistsNormalOfWeil.lean#L170-L253

import Mathlib
import Definitions.hex_11.hex_24.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_KeyRuleOneOfKeyFormula
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_ExistsIsAddFundamentalDomain
import Definitions.hex_76.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyInNormalFormAndArchimedeanConstant
import Definitions.hex_09.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueThetaCharAtPoint
import Definitions.hex_9a.hex_24.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniformisationOfPoint
import Definitions.hex_3c.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilIsIffOfIsGrpPullbackComm
import Definitions.hex_3a.hex_11.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsHolomorphicLieFrame
import Definitions.hex_33.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsDerivAt0OfIsPullback
import Definitions.hex_bc.hex_39.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HolomorphicMapModuliLiftsLocallyToPeriods
import Definitions.hex_83.hex_af.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaFrameOfPreconnected
import Definitions.hex_fd.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsCoordinatesOfRelations
import Definitions.hex_66.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsNormalOfWeil
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Filter Topology Matrix
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ThetaValueCont
open GlobalTheory.KeyPow

theorem GlobalTheory.ThetaValueCont.exists_normal_fibre (hT : ThetaUnifAV) (hmul : Out.MulNSt) {S : Type} [CommRing S] (y : KeyIn S)
    (f : S →+* ℂ) (x : KeyIn ℂ) (hx : KeyPB x y f) (e : (Fin y.P.g → ℂ) → (Over.mk (spMap f) ⟶ y.P.A))
    (hadd : ∀ z w, e (z + w) = e z * e w) (hon : Function.Surjective e)
    (hol : IsHolTo Set.univ fun z => (e z).left) {La : Type} [AddCommGroup La]
    (EF : LinearMap.BilinForm ℤ La) (bs : Module.Basis (Fin y.P.g ⊕ Fin y.P.g) ℤ La)
    (hbs : IsSymplecticBasis (-EF) bs) (P : La →+ (Fin y.P.g → ℂ)) (hker : ∀ z, e z = 1 ↔ z ∈ P.range)
    (hweil : ∀ (k : ℕ) (a a₂ : La) (c : ℂˣ), 0 < k →
      (c : ℂ) = Complex.exp (-(2 * Real.pi * Complex.I) * (EF a a₂ : ℂ) / k) →
      Out.WeilIs y.P.A y.P.L k (e ((k : ℂ)⁻¹ • P a)) (e ((k : ℂ)⁻¹ • P a₂)) (unitOn c)) :
    ∃ (h τ : Matrix (Fin y.P.g) (Fin y.P.g) ℂ) (ab : (Fin y.P.g → ℝ) × (Fin y.P.g → ℝ)) (c : ℂ)
      (W : Fin y.P.g → Fin y.P.g → ℂ),
      τ.IsSymm ∧ ((τ.map Complex.im).PosDef ∧
        ∀ i, h *ᵥ P (bs (.inl i)) = Pi.single i 1 ∧ h *ᵥ P (bs (.inr i)) = τ *ᵥ Pi.single i 1) ∧
      ((∀ i, ab.1 i = 0 ∨ ab.1 i = 1 / 2) ∧ ∀ i, ab.2 i = 0 ∨ ab.2 i = 1 / 2) ∧ c ≠ 0 ∧
      (∀ j z, ⊤ ≤ (e z).left ⁻¹ᵁ y.P.L.U j → ∃ ρ : (Fin y.P.g → ℂ) → ℂ, ρ z ≠ 0 ∧
        (z = 0 → ρ 0 = c * valAt' (spMap f) ((y.P.L.pull (eSec y.P.A)).U fun _ => j) (y.rig.s fun _ => j).val) ∧
        ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ ρ w ∧
          ρ w * thetaChar τ (fun i => (ab.1 i : ℂ)) (fun i => (ab.2 i : ℂ)) (h *ᵥ w) =
            valAt' (e w).left (y.P.L.U j) (y.th.f j)) ∧
      (∀ i, IsDerivAt0 (fun z => (e z).left) (W i) (spMap (Chart.dualMapR f) ≫ (y.v i).left)) ∧
      ∃ (τ' M : Matrix (Fin x.P.g) (Fin x.P.g) ℂ) (a b : Fin x.P.g → ℂ) (c' : ℂ), charHalf _ a b ∧ c' ≠ 0 ∧
        NormalAt x τ' M a b c' ∧
        (Matrix.of fun i => (2 * Real.pi * Complex.I : ℂ) • h *ᵥ W i).det ^ 4 / c ^ 8 = M.det ^ 4 / c' ^ 8 := by sorry
