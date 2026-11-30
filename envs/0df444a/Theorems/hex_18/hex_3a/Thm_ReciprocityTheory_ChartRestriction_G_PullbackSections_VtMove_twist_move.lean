-- Prove2me | Theorems.hex_18.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_VtMove_twist_move
-- name    : ReciprocityTheory.ChartRestriction.G.PullbackSections.VtMove.twist_move
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:07:09.062184+00:00
-- url     : https://prove2.me/theorems/183acd68-8999-5256-a157-14685b86c784
-- title:
--   Vt Move: twist move
-- statement:
--   The Vt Move construction uses the twist move property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/VtMove.lean#L191-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/VtMove.lean#L191-L235

import Definitions.hex_0f.hex_a6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_RegTie
import Definitions.hex_58.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_ThetaMove
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_e6.hex_cc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_MixEnd
import Definitions.hex_fd.hex_1a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_VtMove
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.ChartRestriction.G.PullbackSections.VtMove
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.L2.Pj
variable {S S' : Scheme.{0}} {G : Over S} [GrpObj G] {A : Over S'} [GrpObj A]
  {f : S' ⟶ S} {φ : A.left ⟶ G.left} (hp : IsGrpPullback A G f φ)
  {T : Over S'} {T₀ : Over S} (τ : T.left ⟶ T₀.left) (hτ : τ ≫ T₀.hom = T.hom ≫ f)
variable {L₀ : LB G.left} {L₁ : LB A.left}

theorem ReciprocityTheory.ChartRestriction.G.PullbackSections.VtMove.twist_move (hL₁ : L₁.IsLB) (w : LB.Iso L₁ (L₀.pull φ))
    {ψA : T ⊗ A ⟶ T ⊗ A} {mA : T ⊗ A ⟶ A} (hmA : ψA ≫ snd T A = mA)
    {ψG : T₀ ⊗ G ⟶ T₀ ⊗ G} {mG : T₀ ⊗ G ⟶ G} {hmG : ψG ≫ snd T₀ G = mG}
    (hψ : ψA.left ≫ (psiO hp τ hτ).left = (psiO hp τ hτ).left ≫ ψG.left)
    (hm : mA.left ≫ φ = (psiO hp τ hτ).left ≫ mG.left) {a b : ℤ}
    {α₀ : LB.Gen (LB.LinComb L₀ (K := Fin 2) ![(snd T₀ G).left, mG.left] ![a, -b])}
    {α₁ : LB.Gen (LB.LinComb L₁ (K := Fin 2) ![(snd T A).left, mA.left] ![a, -b])} (hα₁ : α₁.IsGen)
    (hαm : PMaps w ![(snd T A).left, mA.left] ![(snd T₀ G).left, mG.left] ![a, -b] α₁ α₀ (psiO hp τ hτ).left)
    {s₀ : LB.Sec (LPow G L₀ b T₀)} {s₀' : LB.Sec (LPow G L₀ a T₀)} (h₀ : IsTwistPull G L₀ ψG mG hmG a b α₀ s₀ s₀')
    {s : LB.Sec (LPow A L₁ b T)} (hs : TieT hp τ hτ w b s₀ s) :
    ∃ s' : LB.Sec (LPow A L₁ a T), IsTwistPull A L₁ ψA mA hmA a b α₁ s s' ∧ TieT hp τ hτ w a s₀' s' := by sorry
