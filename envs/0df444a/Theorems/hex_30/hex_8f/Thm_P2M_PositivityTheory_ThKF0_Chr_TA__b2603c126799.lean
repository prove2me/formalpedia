-- Prove2me | Theorems.hex_30.hex_8f.Thm_P2M_PositivityTheory_ThKF0_Chr_TA__b2603c126799
-- name    : P2M_PositivityTheory_ThKF0_Chr_TA__b2603c126799
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T21:47:35.459546+00:00
-- url     : https://prove2.me/theorems/308f9049-8cf3-5149-bd90-645d6f3fb61d
-- title:
--   P2 M Positivity Theory Th KF0 Chr TA  b2603c126799: P2 M Positivity Theory Th KF0 Chr TA  b2603c126799
-- statement:
--   The P2 M Positivity Theory Th KF0 Chr TA  b2603c126799 construction uses the P2 M Positivity Theory Th KF0 Chr TA  b2603c126799 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/CharacterAdmissibility/DetConjMulVec.lean#L168-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/CharacterAdmissibility/DetConjMulVec.lean#L168-L211

import Definitions.hex_e2.hex_52.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_CharacterAdmissibility_BoxCancel
import Definitions.hex_47.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryDoubledBlockDiagOneStatement
import Definitions.hex_d2.hex_99.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_CharacterAdmissibility_DetConjMulVec
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
open PositivityTheory PositivityTheory.ThKF0 PositivityTheory.ThKF0.Chr
open Matrix GlobalTheory.WeilM
variable {R : Type} [CommRing R] [Invertible (2 : R)] {E : Type} [CommRing E] [Algebra R E] {c : E →ₐ[R] E}
  {α α₁ β κ κ₁ : Type} [Fintype α] [DecidableEq α] [Fintype α₁] [DecidableEq α₁] [Fintype β] [DecidableEq β]
  [Fintype κ] [Fintype κ₁] {C : TestClass R} {ψ : AddChar R ℂ} {ξ : E}
  {JA : Matrix α α E} {JA₁ : Matrix α₁ α₁ E} {J : Matrix β β E} {ι : Matrix α α₁ E} {x y : α → E}
  {S : V R κ ≃ₗ[R] V R κ} {j : κ₁ → κ} {e : ((κ → R) → ℂ) →ₗ[ℂ] ((κ₁ → R) → ℂ)}

theorem P2M_PositivityTheory_ThKF0_Chr_TA__b2603c126799 [TopologicalSpace R] [TopologicalSpace E] [IsModuleTopology R E] [Module.Free R E] [Module.Finite R E]
    (h : Ax C ψ) (hI : AxInt C) (hS : IsSp S) (hj : Function.Injective j) (he : IsE C ψ S j e)
    (hcard : Fintype.card α = Fintype.card α₁ + 2)
    {d : Darboux (symp c ξ JA J) κ} {d₁ : Darboux (symp c ξ JA₁ J) κ₁}
    (hrel : ∀ u z, Rel S j (d.e u) (d₁.e z) ↔ ∃ b : β → E, u = ι * z + vecMulVec x b)
    (hy : ∀ b, (S (d.e (vecMulVec y b))).2 = 0 ∧ (S (d.e (vecMulVec y b))).1 ∘ j = 0)
    (hy0 : ∀ b : β → E, vecMulVec y b = 0 → b = 0)
    (hsp : ∀ u : Matrix α β E, ∃ z a b, u = ι * z + vecMulVec x a + vecMulVec y b) {χ : Eˣ →* Circle}
    {om : UG c J →* Module.End ℂ ((κ → R) → ℂ)} {om₁ : UG c J →* Module.End ℂ ((κ₁ → R) → ℂ)}
    (hW : IsUWeilB c C ψ ξ JA J d χ om) (hW₁ : IsUWeilB c C ψ ξ JA₁ J d₁ χ om₁)
    (hch : ∀ a : UG c (dbl J) →* ℂˣ, Continuous a → (∀ (p : UG c (dbl J)) (t : GL β E),
      p.1.1 * diagCols (E := E) β = diagCols (E := E) β * t.1 → a p = 1) → a = 1)
    (g : UG c J) : ∀ φ ∈ C.sp κ, e (om g φ) = om₁ g (e φ) := by sorry

alias «PositivityTheory».«ThKF0».«Chr».«TA'» := P2M_PositivityTheory_ThKF0_Chr_TA__b2603c126799
