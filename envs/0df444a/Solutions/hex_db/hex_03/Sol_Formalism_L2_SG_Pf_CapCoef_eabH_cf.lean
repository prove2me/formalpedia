-- Prove2me | solution 1 for Formalism.L2.SG.Pf.CapCoef.eabH_cf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T16:58:02.415512+00:00
-- url     : https://prove2.me/submissions/f0252b45-9056-4083-a1fa-bcb8d4a14224

import Mathlib
import Definitions.hex_02.hex_e1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_BesselDiscreteSeries_InfCharG
import Definitions.hex_e9.hex_83.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CentralCharacters_QuasiDeterminantConjInv
import Definitions.hex_6a.hex_06.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CentralCharacters_AdjointEquivalence
import Definitions.hex_35.hex_35.Def_Formalism_FormalDegreeBessel_FinalIO
import Definitions.hex_30.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CapCoefGen
import Theorems.hex_6e.hex_25.Thm_Formalism_L2_SG_Pf_CapCoef_conj_hpart1
import Theorems.hex_df.hex_69.Thm_Formalism_L2_SG_Pf_CapCoef_conj_hpart2
import Theorems.hex_34.hex_2c.Thm_Formalism_L2_SG_Pf_CapCoef_rdv_cf
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_eb.hex_54.Thm_PI_WeylForKWork_DimensionInduction_Good_inner
import Theorems.hex_10.hex_be.Thm_ReciprocityTheory_ChartRestriction_DS_SmDerA_actM_add
import Theorems.hex_b2.hex_8e.Thm_ReciprocityTheory_ChartRestriction_DS_SmDerA_actM_smul
import Theorems.hex_57.hex_bc.Thm_ReciprocityTheory_ChartRestriction_DS_UnitaryGroupOfForm_actM_add
import Theorems.hex_e0.hex_3c.Thm_ReciprocityTheory_ChartRestriction_DS_UnitaryGroupOfForm_actM_smul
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
    (c d : Fin n) {g : Matrix (Fin n) (Fin n) ℂ} (hg : gᴴ * (Pᴴ * Jm ε * P) * g = Pᴴ * Jm ε * P) :
    Formalism.QuantumDeterminants.EabH (Pᴴ * Jm ε * P) c d f g =
      (inner ℂ a (σ (P * g * Q) ((actM (smE ε σ) (P * Matrix.single c d 1 * Q) x : smD ε σ) : H))) • T := by
  unfold Formalism.QuantumDeterminants.EabH
  have h1 : inG ε (P * Formalism.QuantumDeterminants.hpart1 (Pᴴ * Jm ε * P) (Matrix.single c d 1) * Q) := by
    rw [conj_hpart1 hQP hPQ]; exact SmDerA.inG_cpart1 ε _
  have h2 : inG ε (P * Formalism.QuantumDeterminants.hpart2 (Pᴴ * Jm ε * P) (Matrix.single c d 1) * Q) := by
    rw [conj_hpart2 hQP hPQ]; exact SmDerA.inG_cpart2 ε _
  rw [rdv_cf hσ hQP hPQ a T x f hf h1 hg, rdv_cf hσ hQP hPQ a T x f hf h2 hg, conj_hpart1 hQP hPQ,
    conj_hpart2 hQP hPQ]
  have hY : actM (smE ε σ) (P * Matrix.single c d 1 * Q) =
      actM (smE ε σ) (S7.cpart1 ε (P * Matrix.single c d 1 * Q)) +
        Complex.I • actM (smE ε σ) (S7.cpart2 ε (P * Matrix.single c d 1 * Q)) := by
    conv_lhs => rw [SmDerA.cpart_decomp ε (P * Matrix.single c d 1 * Q)]
    rw [SmDerA.actM_add, SmDerA.actM_smul]
  rw [hY, LinearMap.add_apply, LinearMap.smul_apply, Submodule.coe_add, Submodule.coe_smul, map_add, map_smul,
    inner_add_right, inner_smul_right, add_smul, smul_smul]
end Formalism.L2.SG.Pf.CapCoef
