-- Prove2me | solution 1 for Formalism.L2.Col.recAtT_emb_mem_Mram
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T00:14:45.898854+00:00
-- url     : https://prove2.me/submissions/0bbae599-fa2e-4455-bd97-145bac0802ae

import Mathlib
import Definitions.hex_e2.hex_c1.Def_Formalism_LocalRingCardinality_DataForms
import Definitions.hex_f3.hex_2b.Def_Formalism_LocalToGlobal_Columns_ToHLat
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Definitions.hex_b9.hex_93.Def_Formalism_LocalToGlobal_Columns_PolyFn
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_18.hex_a3.Def_Formalism_LocalToGlobal_Columns_AtTOwedC
import Definitions.hex_2f.hex_9e.Def_Formalism_LocalToGlobal_Columns_AtTOwedS
import Definitions.hex_24.hex_d0.Def_Formalism_LocalToGlobal_Columns_AdjointFrobeniusPreservesRamified
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_86.hex_c4.Def_Formalism_LocalToGlobal_Columns_RecLevel
import Definitions.hex_c5.hex_03.Def_Formalism_LocalToGlobal_Columns_InputsLemmas
import Definitions.hex_bc.hex_1b.Def_Formalism_LocalToGlobal_Columns_CmUnramifiedOfFieldConditions
import Definitions.hex_6a.hex_e2.Def_Formalism_LocalToGlobal_Columns_DGamAut
import Definitions.hex_bd.hex_02.Def_Formalism_LocalRingCardinality_MinkMEqMinkowskiNumber
import Definitions.hex_78.hex_93.Def_Formalism_LocalToGlobal_Columns_Record
import Theorems.hex_80.hex_7e.Thm_Formalism_L2_Col_rhoTC_sum_emb
import Theorems.hex_8f.hex_32.Thm_Formalism_L2_Col_rec_mem_Mram_iff
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Forms
variable {X : Fields} {Pr : Primes X} {R : Ranks} {W : Wts X Pr.Word R} {Λ : ∀ j, LevFam X.E X.K (R.N j) Pr.vGs}
namespace Formalism.L2.Col
theorem _root_.solution (hX : X.Ok) (hPr : Pr.Ok) (hf : X.f = R.f) (σ₀ : X.K →+* ℂ)
    (hσ : ∀ x : X.K, σ₀ (star x) = starRingEnd ℂ (σ₀ x)) (u : Pr.Word) (G : ChainGlob W σ₀) (A : ChainArg W Λ G u) (Ps : CharT X Pr) (hPs : Ps.Ok)
    (hfree : (stepGSD W Λ u 0).Free) (N : AtTNum) (φ : (stepGSD W Λ u 0).EqFun) :
    (stepEv W Λ σ₀ hσ u 0).emb φ ∈ (recAtT hX hPr hf σ₀ hσ u G A Ps hPs hfree N).Mram ↔
      ∀ P : {P // P ∈ Pr.vT u}, NmG (colVal W u 0 (Pr.vT u) Pr.vGs) (Λ 0) P φ = 0 := by
  have hinj : Function.Injective (stepEv W Λ σ₀ hσ u 0).emb :=
    inj_of_li σ₀ _ ((stepGSD W Λ u 0).hB (stepOk W Λ hX u 0))
      ((stepEv W Λ σ₀ hσ u 0).emb_li (stepOk W Λ hX u 0) _ ((stepGSD W Λ u 0).hB (stepOk W Λ hX u 0)).linearIndependent)
  have key : ∀ P : {P // P ∈ Pr.vT u},
      (recAtT hX hPr hf σ₀ hσ u G A Ps hPs hfree N).Nm P ((stepEv W Λ σ₀ hσ u 0).emb φ) =
        (stepEv W Λ σ₀ hσ u 0).emb (NmG (colVal W u 0 (Pr.vT u) Pr.vGs) (Λ 0) P φ) := by
    intro P
    let _ : Fintype (𝓞 X.E ⧸ P.1.asIdeal) := resFintype P.1
    let _ : DecidableEq (𝓞 X.E ⧸ P.1.asIdeal) := Classical.decEq _
    refine Eq.trans ?_ (rhoTC_sum_emb σ₀ hσ u hfree P φ)
    exact LinearMap.sum_apply (M₂ := StCl W Λ u 0 → FrS X σ₀ (R.N 0) → ℂ) _ _ _
  refine (rec_mem_Mram_iff (recAtT hX hPr hf σ₀ hσ u G A Ps hPs hfree N) ((stepEv W Λ σ₀ hσ u 0).emb φ)).trans ?_
  constructor
  · intro h P
    have h2 := h.2 P
    rw [key P] at h2
    exact hinj (h2.trans (map_zero _).symm)
  · intro h
    refine ⟨(Submodule.subset_span ⟨φ, rfl⟩ : (stepEv W Λ σ₀ hσ u 0).emb φ ∈ (stepEv W Λ σ₀ hσ u 0).Fi), fun P => ?_⟩
    rw [key P, h P, map_zero]
    rfl
end Formalism.L2.Col
