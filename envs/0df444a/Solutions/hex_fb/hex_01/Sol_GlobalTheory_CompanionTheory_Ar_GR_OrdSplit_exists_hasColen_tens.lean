-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.GR.OrdSplit.exists_hasColen_tens
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:05:10.601561+00:00
-- url     : https://prove2.me/submissions/cd6eee5c-369a-4cb7-9934-dfb4dba75412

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
import Definitions.hex_a2.hex_9b.Def_ReciprocityTheory_DualLattices_CharTableIsUnit
import Definitions.hex_e0.hex_c0.Def_ReciprocityTheory_DualLattices_IsUnitDetOfSpanEq
import Definitions.hex_b0.hex_0c.Def_ReciprocityTheory_DualLattices_FourierMapSmulLambdaWeight
import Definitions.hex_3f.hex_a8.Def_ReciprocityTheory_DualLattices_VIntCastLtOneOfDvd
import Definitions.hex_d1.hex_c5.Def_ReciprocityTheory_DualLattices_PrimeHopfOrderOfAddEquiv
import Definitions.hex_96.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HopfOrderContainsAddCharactersStatement
import Definitions.hex_05.hex_34.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TensorProductHopfOrdersStatement
import Definitions.hex_ce.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_OrderPSquaredExtremalColength
import Theorems.hex_75.hex_90.Thm_GlobalTheory_CompanionTheory_Ar_GR_OrdSplit_intFun_eq_span
import Theorems.hex_d7.hex_3a.Thm_GlobalTheory_CompanionTheory_Ar_GR_OrdSplit_charTable_det_sq
import Theorems.hex_bc.hex_d8.Thm_GlobalTheory_CompanionTheory_Relay_tensor_product_hopf_orders
import Theorems.hex_04.hex_20.Thm_GlobalTheory_T_tensor_product_hopf_orders
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3
import Theorems.hex_78.hex_7f.Thm_ReciprocityTheory_PGsh_Up_U3_IsTeich_ne_zero
import Theorems.hex_20.hex_fe.Thm_ReciprocityTheory_PGsh_Up_U3_exists_charEquiv
import Theorems.hex_8c.hex_5f.Thm_ReciprocityTheory_PGsh_Up_U3_exists_primRoot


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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.GR GlobalTheory.CompanionTheory.Ar.GR.OrdSplit
variable {C : Type} [Field C] [IsAlgClosed C] [CharZero C] {v : Valuation C NNReal}
  {R : Type} [CommRing R] [Algebra R C]
namespace GlobalTheory.CompanionTheory.Ar.GR.OrdSplit
theorem _root_.solution (p : ℕ) [Fact p.Prime] (hv : v.Integers R) (hp : v (p : C) < 1) :
    ∃ c : NNReal, HasColen R v (tens (Submodule.span R (Set.range fun (ψ : AddChar (ZMod p) C)
      (x : ZMod p) => ψ x)) (intFun R (ZMod p))) c ∧ c ^ 2 = v (p : C) ^ (p ^ 2) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨ζ, hζ⟩ := ReciprocityTheory.PGsh.Up.U3.exists_primRoot (p := p) (C := C)
  obtain ⟨e, -, -⟩ := ReciprocityTheory.PGsh.Up.U3.exists_charEquiv hζ
  let A₁ : HopfOrder (C := C) R (ZMod p) := multOrder' v hv e
  let A₂ : HopfOrder (C := C) R (ZMod p) := constOrder
  obtain ⟨AA, hcar, -, -, -, -, hcol⟩ := GlobalTheory.T.tensor_product_hopf_orders p C v R hv hp (ZMod p) (ZMod p) A₁ A₂
  have h1 : A₁.carrier = Submodule.span R (Set.range fun (ψ : AddChar (ZMod p) C)
      (x : ZMod p) => ψ x) := by
    show Submodule.span R (Set.range fun j : ZMod p => ((e j : AddChar (ZMod p) C) : ZMod p → C)) = _
    congr 1
    ext f
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨e j, rfl⟩
    · rintro ⟨ψ, rfl⟩
      exact ⟨e.symm ψ, by simp⟩
  have h2 : A₂.carrier = intFun R (ZMod p) := by
    refine le_antisymm A₂.le_int ?_
    rw [intFun_eq_span, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    refine Submodule.subset_span ⟨j, ?_⟩
    funext x
    by_cases h : x = j
    · subst h
      simp
    · simp [h, Matrix.one_apply]
  have hc₁ : HasColen R v A₁.carrier (v (Matrix.of fun x j : ZMod p => e j x).det) :=
    ⟨Matrix.of fun x j : ZMod p => e j x, rfl, rfl⟩
  have hc₂ : HasColen R v A₂.carrier 1 :=
    ⟨1, by rw [h2, intFun_eq_span], by simp⟩
  refine ⟨v (Matrix.of fun x j : ZMod p => e j x).det ^ Fintype.card (ZMod p) *
    1 ^ Fintype.card (ZMod p), ?_, ?_⟩
  · have h3 := hcol _ _ hc₁ hc₂
    rw [hcar, h1, h2] at h3
    exact h3
  · rw [ZMod.card, one_pow, _root_.mul_one, ← pow_mul, mul_comm p 2, pow_mul, charTable_det_sq,
      ← pow_mul, sq]
end GlobalTheory.CompanionTheory.Ar.GR.OrdSplit
