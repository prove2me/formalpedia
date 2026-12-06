-- Prove2me | solution 1 for GlobalTheory.Adopt.finite_infinite_psi_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:48:29.549907+00:00
-- url     : https://prove2.me/submissions/57457c2f-55e5-478c-9ba3-715dd227b710

import Mathlib
import Definitions.hex_07.hex_2d.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_InfClassAt
import Definitions.hex_f1.hex_51.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DictAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_6e.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOneOfConjMemOfPow
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_77.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteInfinitePsiBounds
import Theorems.hex_28.hex_d4.Thm_GlobalTheory_FunObj_ClassReps_neat
import Theorems.hex_dc.hex_f8.Thm_GlobalTheory_FunObj_deltaForm_eq_zero
import Theorems.hex_99.hex_91.Thm_GlobalTheory_FunObj_deltaForm_right
import Theorems.hex_91.hex_3a.Thm_TestFunctionNorms_GlobalTheory_CompanionTheory_TestVal_castVV_mem
import Theorems.hex_00.hex_7d.Thm_TestFunctionNorms_GlobalTheory_CompanionTheory_TestVal_castVV_rhoVr_mul
import Theorems.hex_c9.hex_1c.Thm_TestFunctionNorms_GlobalTheory_CompanionTheory_TestVal_castVV_zero
import Theorems.hex_53.hex_2e.Thm_TestFunctionNorms_GlobalTheory_CompanionTheory_TestVal_del_le_nab
import Theorems.hex_a6.hex_b4.Thm_TestFunctionNorms_GlobalTheory_CompanionTheory_TestVal_inLat_of_mem
import Theorems.hex_d9.hex_6c.Thm_TestFunctionNorms_GlobalTheory_CompanionTheory_TestVal_latAt_eq
import Theorems.hex_5d.hex_23.Thm_TestFunctionNorms_GlobalTheory_CompanionTheory_TestVal_nabAtr_map
import Theorems.hex_34.hex_ec.Thm_TestFunctionNorms_GlobalTheory_CompanionTheory_TestVal_nrm_castVV
import Theorems.hex_90.hex_de.Thm_TestFunctionNorms_GlobalTheory_CompanionTheory_TestVal_nrm_nonneg
import Theorems.hex_10.hex_01.Thm_TestFunctionNorms_GlobalTheory_CompanionTheory_TestVal_nrm_transport
import Theorems.hex_c2.hex_13.Thm_TestFunctionNorms_GlobalTheory_CompanionTheory_TestVal_nrm_zero
import Theorems.hex_f4.hex_e6.Thm_TestFunctionNorms_GlobalTheory_CompanionTheory_TestVal_orth_inv
import Theorems.hex_5f.hex_ae.Thm_TestFunctionNorms_GlobalTheory_CompanionTheory_TestVal_topVal_eq
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV Formalism.UG
open GlobalTheory.ChiGrid GlobalTheory.TestLat
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct ComplexOrder
namespace GlobalTheory.FunObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Delta
variable {Γ A K M : Type} [Group Γ] [Group A] [Field K] [AddCommGroup M] [Module K M]
  (ι : Γ →* A) (U : Subgroup A) (ρ : Γ →* Module.End K M)
end Delta
end GlobalTheory.FunObj
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV Formalism.UG
open GlobalTheory.ChiGrid GlobalTheory.TestLat
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct ComplexOrder
namespace GlobalTheory.FunObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Delta
variable {Γ A K M : Type} [Group Γ] [Group A] [Field K] [AddCommGroup M] [Module K M]
  (ι : Γ →* A) (U : Subgroup A) (ρ : Γ →* Module.End K M)
end Delta
end GlobalTheory.FunObj
end
end
section
namespace TestFunctionNorms
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim GlobalTheory.TestLat GlobalTheory.SumSize GlobalTheory.CoefModel
open Formalism.UG
open scoped ComplexOrder
namespace GlobalTheory.CompanionTheory.TestVal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc}
theorem delta_cases (rp : ClassReps G) (c : G.ClPlus) (v : WtSp G) (g : GLf G) :
    rp.delta c v g = 0 ∨ ∃ (γ : UR D.sp.cm (Xp G).gram) (k : GLf G), k ∈ G.Kplus ∧ g = ratIn G γ * (rp.x c : GLf G) * k ∧
      rp.delta c v g = rhoW G γ v := by
  by_cases h : ∃ (γ : UR D.sp.cm (Xp G).gram), ∃ k ∈ G.Kplus, g = ratIn G γ * (rp.x c : GLf G) * k
  · obtain ⟨γ, k, hk, rfl⟩ := h
    refine Or.inr ⟨γ, k, hk, rfl, ?_⟩
    unfold ClassReps.delta
    rw [deltaForm_right _ _ _ _ _ _ hk, deltaForm_left, deltaForm_self _ _ _ _ _ (ClassReps.neat rp c)]
  · exact Or.inl (deltaForm_eq_zero _ _ _ _ _ _ fun γ u hu he => h ⟨γ, u, hu, he⟩)
end GlobalTheory.CompanionTheory.TestVal
end
end
end TestFunctionNorms
end
section
namespace TestFunctionNorms
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim GlobalTheory.TestLat GlobalTheory.SumSize GlobalTheory.CoefModel
open Formalism.UG
open scoped ComplexOrder
namespace GlobalTheory.CompanionTheory.TestVal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc}
theorem inf_aux {W : G.Weil} (S : GridChoice W Set.univ) (rp : ClassReps G) (σ : D.what₂.LL →+* ℂ) (c : G.ClPlus) (u : WtSp G)
    (x : FinPt G (.top 0)) :
    NrmLe _ σ (topVal S (rp.delta c u) x)
      (nrm (LaP G) (fun τ => (gramKd (emb D) (Xp G).gram τ).map σ) (mapVV σ _ u)) := by
  rw [topVal_eq]
  refine ⟨_, rfl, ?_⟩
  rcases delta_cases rp c u (finG (Xp G) x) with h0 | ⟨γ, k, hk, hx, e⟩
  · rw [h0]
    rw [castVV_zero, map_zero, map_zero, nrm_zero]
    exact nrm_nonneg σ _
  · rw [e, show rhoW G γ u = rhoVr (labLL D) (LaP G) γ.1 u from rfl, castVV_rhoVr_mul, nrm_castVV,
      nrm_transport (Xp G) _ σ _ (orth_inv S γ)]
end GlobalTheory.CompanionTheory.TestVal
end
end
end TestFunctionNorms
end
section
namespace TestFunctionNorms
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim GlobalTheory.TestLat GlobalTheory.SumSize GlobalTheory.CoefModel
open Formalism.UG
open scoped ComplexOrder
namespace GlobalTheory.CompanionTheory.TestVal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc}
theorem pullback_fin_relation {W : G.Weil} (S : GridChoice W Set.univ) (rp : ClassReps G) (w : PlL D) (c : G.ClPlus) (u : WtSp G)
    (hu : u ∈ wLat G (rp.lat c)) (x : FinPt G (.top 0)) :
    InLat _ w 0 (GlobalTheory.SumSize.latAt S (.top 0) x) (topVal S (rp.delta c u) x) := by
  rw [topVal_eq]
  refine inLat_of_mem _ w ?_
  rcases delta_cases rp c u (finG (Xp G) x) with h0 | ⟨γ, k, hk, hx, e⟩
  · rw [h0]
    rw [castVV_zero, map_zero]
    exact zero_mem _
  · rw [e, show rhoW G γ u = rhoVr (labLL D) (LaP G) γ.1 u from rfl, castVV_rhoVr_mul, latAt_eq S rp c x γ hk hx]
    exact castVV_mem _ (nabAtr_map _ _ _ _ _ (del_le_nab _ _ _ hu))
end GlobalTheory.CompanionTheory.TestVal
end
end
end TestFunctionNorms
end
section
namespace TestFunctionNorms
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim GlobalTheory.TestLat GlobalTheory.SumSize GlobalTheory.CoefModel
open Formalism.UG
open scoped ComplexOrder
namespace GlobalTheory.CompanionTheory.TestVal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc}
theorem finPsi_infPsi : GlobalTheory.FunPr.Hypotheses₂ → FinPsiK ∧ InfPsiK := by
  intro _
  constructor
  · refine ⟨0, fun CF _ => ⟨0, fun ε C _ => ⟨0, ?_⟩⟩⟩
    intro D large₂ _ _ Γ _ _ Pl0 T A Ks _ _ _ R F s ch _ _ _ w c u hu x
    exact pullback_fin_relation _ _ w c u hu x
  · refine ⟨0, fun CF _ => ⟨0, fun ε C _ => ⟨0, ?_⟩⟩⟩
    intro D large₂ _ _ Γ _ _ Pl0 T A Ks _ _ _ R F s ch _ _ _ σ c u x
    exact inf_aux _ _ σ c u x
end GlobalTheory.CompanionTheory.TestVal
end
end
end TestFunctionNorms
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SumSize GlobalTheory.RowClaim
theorem solution : GlobalTheory.FunPr.Hypotheses₂ → FinPsiK ∧ InfPsiK := by
  first | exact @TestFunctionNorms.GlobalTheory.CompanionTheory.TestVal.finPsi_infPsi | exact TestFunctionNorms.GlobalTheory.CompanionTheory.TestVal.finPsi_infPsi | (intros; apply TestFunctionNorms.GlobalTheory.CompanionTheory.TestVal.finPsi_infPsi <;> assumption)
