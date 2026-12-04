-- Prove2me | solution 1 for Formalism.L2.SG.DiamondFree.fixedDimCols_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T17:43:44.225351+00:00
-- url     : https://prove2.me/submissions/04e99925-7994-4f22-8572-ad6217e0fa26

import Mathlib
import Definitions.hex_b4.hex_37.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_ClassAct
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Definitions.hex_c0.hex_fe.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_DiamondFree
import Theorems.hex_f7.hex_c1.Thm_Formalism_L2_SG_DiamondFree_RamFunX_mem_fixF
import Theorems.hex_61.hex_b3.Thm_Formalism_L2_SG_DiamondFree_RamFunX_finrank_fixF_mul
import Theorems.hex_c7.hex_e9.Thm_Formalism_L2_Col_GSD_Slice_split_dia
import Theorems.hex_d1.hex_20.Thm_Formalism_L2_Col_GSD_exists_slice
import Theorems.hex_c1.hex_25.Thm_Formalism_L2_Col_GSD_finiteDimensional_EqFun
import Theorems.hex_c6.hex_02.Thm_Formalism_L2_Col_RamFun_trl_apply
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_0a.hex_c6.Thm_Formalism_L2_Col_card_resU
import Theorems.hex_e2.hex_17.Thm_Formalism_L2_Col_colDiaFree


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.DiamondFree
open Formalism.L2.Col Formalism.BasicNotions Formalism.HermitianLatticesTheory
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
open Classical
namespace Formalism.L2.SG.DiamondFree
theorem _root_.solution (hX : X.Ok) (hPr : Pr.Ok) (hbig : 2 * X.f * R.k < Pr.g 0 - 1) (u : Pr.Word)
    (P : {P // P ∈ Pr.vT u}) : FixedDimCols W Ch u P := by
  let _ : ∀ P : {P // P ∈ Pr.vT u}, Fintype (𝓞 X.E ⧸ P.1.asIdeal)ˣ := fun P => fintypeResU P.1
  obtain ⟨σ⟩ := (colGSD W Ch u 0).exists_slice (DiaG X.E (Pr.vT u)) (colDiaFree W Ch hX hPr hbig u)
  have : FiniteDimensional X.K ((colGSD W Ch u 0).restr σ.T).EqFun :=
    GSD.finiteDimensional_EqFun _ ((colGSD W Ch u 0).restr_ok (colOk W Ch hX u 0) σ.T)
  have hmap : (FixPart W Ch u P).map (σ.split : ColV W Ch u 0 →ₗ[X.K] _) =
      RamFunX.fixF X.K (fun P : {P // P ∈ Pr.vT u} => (𝓞 X.E ⧸ P.1.asIdeal)ˣ)
        ((colGSD W Ch u 0).restr σ.T).EqFun P := by
    ext F
    constructor
    · rintro ⟨φ, hφ, rfl⟩
      rw [RamFunX.mem_fixF]
      intro g
      have hfix : diaOp W Ch u 0 P g φ = φ := by
        have := (Submodule.mem_iInf _).1 hφ g
        rwa [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at this
      funext c
      rw [RamFun.trl_apply]
      refine (σ.split_dia (Pi.mulSingle P g) c φ).symm.trans ?_
      show σ.split (diaOp W Ch u 0 P g φ) c = σ.split φ c
      rw [hfix]
    · intro hF
      refine ⟨σ.split.symm F, ?_, σ.split.apply_symm_apply F⟩
      refine (Submodule.mem_iInf _).2 fun g => ?_
      rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero]
      apply σ.split.injective
      funext c
      have e := σ.split_dia (Pi.mulSingle P g) c (σ.split.symm F)
      refine e.trans ?_
      rw [σ.split.apply_symm_apply]
      exact congrFun ((RamFunX.mem_fixF X.K _ _ P F).1 hF g) c
  have h1 := RamFunX.finrank_fixF_mul X.K (fun P : {P // P ∈ Pr.vT u} => (𝓞 X.E ⧸ P.1.asIdeal)ˣ)
    ((colGSD W Ch u 0).restr σ.T).EqFun P
  rw [← hmap, LinearEquiv.finrank_map_eq] at h1
  unfold FixedDimCols
  rw [σ.split.finrank_eq, ← h1, ← card_resU hPr u P, Nat.card_eq_fintype_card]
end Formalism.L2.SG.DiamondFree
