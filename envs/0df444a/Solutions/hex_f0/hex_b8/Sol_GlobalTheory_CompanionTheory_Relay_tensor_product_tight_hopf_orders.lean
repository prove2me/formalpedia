-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Relay.tensor_product_tight_hopf_orders
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:06:21.570983+00:00
-- url     : https://prove2.me/submissions/bbb9098a-bce1-4490-8272-20b2d45b7cb4

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_54.hex_9f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_NonzeroLocus
import Definitions.hex_42.hex_3f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsFinFlatSub
import Definitions.hex_54.hex_23.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Algebra__QuotientByFiniteFlatStatement_f78b19e861f50157
import Definitions.hex_77.hex_b8.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Algebra__ZarhinStatement_5859ff56c184faee
import Definitions.hex_52.hex_a3.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_HodgeTateDatumStatement
import Definitions.hex_65.hex_aa.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_OrdinaryCurveStatement
import Definitions.hex_fb.hex_b5.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_PolarisedFlagStatement
import Definitions.hex_40.hex_e9.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ReTens
import Definitions.hex_07.hex_40.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TensorProductTightHopfOrders
import Theorems.hex_3f.hex_d4.Thm_PositivityTheory_HtPt_Re_ret_af
import Theorems.hex_0f.hex_42.Thm_PositivityTheory_HtPt_Re_ret_om
import Theorems.hex_79.hex_ba.Thm_PositivityTheory_HtPt_Re_tens_hopf
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi
open ReciprocityTheory.ChartRestriction.G.Chart (sp spMap)
open scoped CategoryTheory.Obj CategoryTheory.MonObj
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.CompanionTheory.Relay
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (R : Type) [CommRing R] [Algebra R C], v.Integers R → v (p : C) < 1 → ∀ (N₁ : Type) [AddCommGroup N₁] [Fintype N₁] [DecidableEq N₁], ∀ (N₂ : Type) [AddCommGroup N₂] [Fintype N₂] [DecidableEq N₂], ∀ (A₁ : HopfOrder (C := C) R N₁) (A₂ : HopfOrder (C := C) R N₂), (∀ x : N₁, p • x = 0) → (∀ x : N₂, p • x = 0) → IsTight v p A₁.carrier → IsTight v p A₂.carrier → IsTight v p (tens A₁.carrier A₂.carrier) := by
  intro p _ C _ _ _ v R _ _ hv hp N₁ _ _ _ N₂ _ _ _ A₁ A₂ _ _ h1 h2
  unfold IsTight at h1 h2 ⊢
  obtain ⟨a1, c1, o1, hA1, hC1, hO1, e1, f1⟩ := h1
  obtain ⟨a2, c2, o2, hA2, hC2, hO2, e2, f2⟩ := h2
  obtain ⟨AA, hAA, hl, hr, s1, s2, hcol⟩ := PositivityTheory.HtPt.Re.tens_hopf p C v R hv hp N₁ N₂ A₁ A₂
  rw [← hAA]
  have st1 : ∀ g ∈ AA.carrier, (fun x : N₁ × N₂ =>
      g ((AddMonoidHom.inl N₁ N₂) ((AddMonoidHom.fst N₁ N₂) x))) ∈ AA.carrier := by
    intro g hg
    simpa using s1 g hg
  have st2 : ∀ g ∈ AA.carrier, (fun x : N₁ × N₂ =>
      g ((AddMonoidHom.inr N₁ N₂) ((AddMonoidHom.snd N₁ N₂) x))) ∈ AA.carrier := by
    intro g hg
    simpa using s2 g hg
  have hAF := PositivityTheory.HtPt.Re.ret_af p C v R hv hp (N₁ × N₂) AA N₁ N₂ (AddMonoidHom.inl N₁ N₂)
    (AddMonoidHom.fst N₁ N₂) (AddMonoidHom.inr N₁ N₂) (AddMonoidHom.snd N₁ N₂)
    (fun y => by simp) (fun y => by simp) (fun x => by simp) (fun y => by simp) (fun y => by simp)
    st1 st2 a1 a2 (by rw [hl]; exact hA1) (by rw [hr]; exact hA2)
  have hOm := PositivityTheory.HtPt.Re.ret_om hv AA (AddMonoidHom.inl N₁ N₂)
    (AddMonoidHom.fst N₁ N₂) (AddMonoidHom.inr N₁ N₂) (AddMonoidHom.snd N₁ N₂)
    (fun y => by simp) (fun y => by simp) (fun x => by simp) (fun y => by simp) (fun y => by simp)
    st1 st2 o1 o2 (by rw [hl]; exact hO1) (by rw [hr]; exact hO2)
  refine ⟨a1 * a2, c1 ^ Fintype.card N₂ * c2 ^ Fintype.card N₁, o1 * o2, hAF, hcol c1 c2 hC1 hC2, hOm, ?_, ?_⟩
  · rw [Fintype.card_prod, mul_pow]
    have k1 : a1 ^ (Fintype.card N₁ * Fintype.card N₂ * (p - 1)) =
        (a1 ^ (Fintype.card N₁ * (p - 1))) ^ Fintype.card N₂ := by
      rw [← pow_mul]
      congr 1
      ring
    have k2 : a2 ^ (Fintype.card N₁ * Fintype.card N₂ * (p - 1)) =
        (a2 ^ (Fintype.card N₂ * (p - 1))) ^ Fintype.card N₁ := by
      rw [← pow_mul]
      congr 1
      ring
    rw [k1, k2, e1, e2]
    ring
  · rw [Fintype.card_prod, mul_pow]
    have k1 : o1 ^ (Fintype.card N₁ * Fintype.card N₂) = (o1 ^ Fintype.card N₁) ^ Fintype.card N₂ :=
      pow_mul _ _ _
    have k2 : o2 ^ (Fintype.card N₁ * Fintype.card N₂) = (o2 ^ Fintype.card N₂) ^ Fintype.card N₁ := by
      rw [← pow_mul, _root_.mul_comm (Fintype.card N₂)]
    rw [k1, k2, f1, f2]
    ring
end _root_.GlobalTheory.CompanionTheory.Relay
