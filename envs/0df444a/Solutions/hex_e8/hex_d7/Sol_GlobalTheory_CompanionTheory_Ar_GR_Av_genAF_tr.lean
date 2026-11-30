-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.GR.Av.genAF_tr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:05:09.536815+00:00
-- url     : https://prove2.me/submissions/87871435-37a5-4c49-9bdc-cfe133d3704b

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
import Definitions.hex_01.hex_98.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PolarisedAugmentationTheoremStatement
import Definitions.hex_59.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsAddEquiv
import Theorems.hex_b8.hex_c7.Thm_GlobalTheory_CompanionTheory_Ar_GR_Av_afFun_iff
import Theorems.hex_82.hex_01.Thm_GlobalTheory_CompanionTheory_Ar_GR_Av_invFun_bot
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi
open ReciprocityTheory.ChartRestriction.G.Chart (sp spMap)
open scoped CategoryTheory.Obj CategoryTheory.MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.GR GlobalTheory.CompanionTheory.Ar.GR.Av
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C]
  {X N : Type} [AddCommGroup X] [AddCommGroup N] (e : N ≃+ X)
variable {M : Submodule R (X → C)} {M' : Submodule R (N → C)}
namespace GlobalTheory.CompanionTheory.Ar.GR.Av
theorem _root_.solution (h : ∀ f, f ∈ M ↔ f ∘ e ∈ M') (p : ℕ) (hG : GenAF p M ⊥) : GenAF p M' ⊥ := by
  have hinv : ∀ f, f ∈ invFun M ⊥ ↔ f ∘ e ∈ invFun M' ⊥ := fun f => by
    rw [invFun_bot, invFun_bot]; exact h f
  intro f hf
  have h1 : f ∘ e.symm ∈ invFun M ⊥ := (hinv _).2 (by rwa [comp_symm])
  have h2 := hG h1
  have h3 : trA R C e (f ∘ e.symm) ∈ (Algebra.adjoin R
      ((afFun p (invFun M ⊥) : Submodule R (X → C)) : Set (X → C))).map (trA R C e) :=
    ⟨_, h2, rfl⟩
  rw [AlgHom.map_adjoin] at h3
  have h4 : trA R C e (f ∘ e.symm) = f := comp_symm e f
  rw [h4] at h3
  refine Algebra.adjoin_mono ?_ h3
  rintro _ ⟨a, ha, rfl⟩
  exact (afFun_iff e hinv p a).1 ha
end GlobalTheory.CompanionTheory.Ar.GR.Av
