-- Prove2me | solution 1 for Formalism.L2.SG.Pf.CapCoef.top_cf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T16:59:59.100726+00:00
-- url     : https://prove2.me/submissions/c5c80772-88b9-45d0-8489-5c5f656f88e9

import Mathlib
import Definitions.hex_02.hex_e1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_BesselDiscreteSeries_InfCharG
import Definitions.hex_e9.hex_83.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CentralCharacters_QuasiDeterminantConjInv
import Definitions.hex_6a.hex_06.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CentralCharacters_AdjointEquivalence
import Definitions.hex_35.hex_35.Def_Formalism_FormalDegreeBessel_FinalIO
import Definitions.hex_30.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CapCoefGen
import Theorems.hex_db.hex_03.Thm_Formalism_L2_SG_Pf_CapCoef_eabH_cf
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_eb.hex_54.Thm_PI_WeylForKWork_DimensionInduction_Good_inner
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.CapCoef
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {P Q : Matrix (Fin n) (Fin n) ℂ}
namespace Formalism.L2.SG.Pf.CapCoef
theorem _root_.solution (hσ : IsURepOn (UJset ε) σ) (hQP : Q * P = 1) (hPQ : P * Q = 1) (a : H) (T : E)
    (x : smD ε σ) (f : Matrix (Fin n) (Fin n) ℂ → E)
    (hf : ∀ h, hᴴ * (Pᴴ * Jm ε * P) * h = Pᴴ * Jm ε * P → f h = (inner ℂ a (σ (P * h * Q) x)) • T)
    (u : ℂ) (c d : Fin n) {g : Matrix (Fin n) (Fin n) ℂ} (hg : gᴴ * (Pᴴ * Jm ε * P) * g = Pᴴ * Jm ε * P) :
    Formalism.QuantumDeterminants.Top (Formalism.QuantumDeterminants.EabH (Pᴴ * Jm ε * P)) u c d f g =
      (inner ℂ a (σ (P * g * Q) ((Formalism.REAL.Tm (Ec ε σ P Q) u c d x : smD ε σ) : H))) • T := by
  unfold Formalism.QuantumDeterminants.Top Formalism.REAL.Tm
  rw [eabH_cf hσ hQP hPQ a T x f hf c d hg, hf g hg]
  by_cases hcd : c = d
  · rw [if_pos hcd, if_pos hcd, LinearMap.add_apply, Submodule.coe_add, map_add, inner_add_right, add_smul,
      Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, Module.End.one_apply, Submodule.coe_smul, map_smul,
      inner_smul_right, smul_smul]
    rfl
  · rw [if_neg hcd, if_neg hcd, zero_add, zero_add]
    rfl
end Formalism.L2.SG.Pf.CapCoef
