-- Prove2me | Theorems.hex_46.hex_23.Thm_GlobalTheory_CombInd_DualComb_pn_neg_step
-- name    : GlobalTheory.CombInd.DualComb.pn_neg_step
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T06:35:12.466923+00:00
-- url     : https://prove2.me/theorems/46232bdd-3b14-5a94-8289-93513bfddea2
-- title:
--   Dual Comb: pn neg step
-- statement:
--   The Dual Comb construction uses the pn neg step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AdelicDivisorInducedNeg.lean#L151-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AdelicDivisorInducedNeg.lean#L151-L194

import Mathlib
import Definitions.hex_98.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ImaginaryRootNeZero
import Definitions.hex_c3.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MetsOfParOf
import Definitions.hex_70.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InducedMetricPow
import Definitions.hex_53.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FromModelAdd
import Definitions.hex_2c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FromModelNeg
import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsHodgeFrameIff
import Definitions.hex_46.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DegFrame
import Definitions.hex_40.hex_b3.Def_Development_AbelianVarietyTheory_Statements_HeightBoundStatement_HTBoundSt
import Definitions.hex_77.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LineModel
import Definitions.hex_16.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ArBirational_e57ed7bed4c64c7a
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_86.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AltSumMultilinear
import Definitions.hex_d0.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ArakelovTopUnique
import Definitions.hex_3a.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InducedMetricPullbackStatement
import Definitions.hex_24.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InducedMetricPowStatement
import Definitions.hex_38.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdmissibleModelsOfHtBound
import Definitions.hex_5c.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FromModelOfLocMax
import Definitions.hex_86.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsModelPresentingDivisorStatement
import Definitions.hex_46.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FamilyMetricsSmoothStatement
import Definitions.hex_ef.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MetricConjugationSymmetryStatement
import Definitions.hex_d7.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicDivisorInducedNeg
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_bf.hex_7c.Thm_GlobalTheory_ProjVar_Var_Met_SmoothOn_mPow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueCx
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CombInd GlobalTheory.CombInd.DualComb
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
  {Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c β} {F : Type} [Field F] [NumberField F] {e : F ≃+* c.F} (Y : FlagCpt Z e)
variable {σ : F →+* ℂ} (G : EigMet Z (embOf e σ))

theorem GlobalTheory.CombInd.DualComb.pn_neg_step {σ : F →+* ℂ} (G G' : EigMet Z (embOf e σ)) (hG : G = G') (n n' : Letter Dw → ℤ) (hn : n' = -n)
    (m : ℕ+) {Lp : LB Y.Y.X} {r : Lp.ι → Y.Y.Fnˣ} (hr : Presents ((m : ℕ) • divOf Y n) Lp r) {i : Lp.ι}
    (y : Pts Y.Y σ) (hi : under y ∈ Lp.U i) (φ₀ : ℝ)
    (hinf : ∀ f : Y.Y.Fn, ((m : ℕ) • divOf Y n).RegularAt (under y) f →
      Real.exp (-(2 * ((m : ℕ) : ℝ) * (((1 : ℕ+) : ℕ) : ℝ) * (0 : InfinitePlace F → ℝ) (InfinitePlace.mk σ))) *
        Var.pn Y.Y σ _ (Var.mPow Y.Y σ _ (m : ℕ) (Y.met G n)) (Var.cx Y.Y σ f) y =
          ‖ratVal (f * (r i : Y.Y.Fn)) y‖ ^ 2 * Real.exp (-φ₀))
    (f : Y.Y.Fn) (hf : ((m : ℕ) • divOf Y n').RegularAt (under y) f) :
    Real.exp (-(2 * ((m : ℕ) : ℝ) * (((1 : ℕ+) : ℕ) : ℝ) * (0 : InfinitePlace F → ℝ) (InfinitePlace.mk σ))) *
      Var.pn Y.Y σ _ (Var.mPow Y.Y σ _ (m : ℕ) (Y.met G' n')) (Var.cx Y.Y σ f) y =
        ‖ratVal (f * (((r i)⁻¹ : Y.Y.Fnˣ) : Y.Y.Fn)) y‖ ^ 2 * Real.exp (-(-φ₀)) := by sorry
