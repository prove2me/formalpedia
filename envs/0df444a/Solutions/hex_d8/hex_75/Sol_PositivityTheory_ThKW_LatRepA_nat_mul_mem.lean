-- Prove2me | solution 1 for PositivityTheory.ThKW.LatRepA.nat_mul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:11:34.430072+00:00
-- url     : https://prove2.me/submissions/42cece7c-5d02-4a91-bfe4-00a1b1b7e236

import Definitions.hex_dc.hex_d9.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_GoodLat
import Definitions.hex_07.hex_c1.Def_GroundTheory_GlobalFields_Adele_Compact
import Definitions.hex_cb.hex_c6.Def_GroundTheory_GlobalFields_Adele_Approximation
import Definitions.hex_f4.hex_39.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceDualB
import Definitions.hex_a9.hex_3d.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_LatRepA
import Theorems.hex_ee.hex_dd.Thm_PositivityTheory_ThKW_LatRepA_algebraMap_int_mem
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_2c.hex_0e.Thm_Formalism_IndefR_Fin_PDB_exists_nat_mul_mem
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_08.hex_da.Thm_GlobalTheory_AdeleBaseChange_algebraMap_int_mem
import Theorems.hex_91.hex_ca.Thm_GlobalTheory_NatMulMemUnitaryExistence_exists_nat_mul_mem
import Theorems.hex_da.hex_35.Thm_GroundTheory_Global_exists_sub_mem_integralFiniteAdeles


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Topology
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF MeasureTheory GlobalTheory.FinWeil GlobalTheory.FinLatF
open PositivityTheory PositivityTheory.ThKW
open PositivityTheory.ThKW.LatRepA
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {nS nT : ℕ}
set_option linter.unusedSectionVars false
namespace PositivityTheory.ThKW.LatRepA
theorem _root_.solution (β : Af F) : ∃ N : ℕ, 0 < N ∧ N • β ∈ GroundTheory.Global.integralFiniteAdeles (𝓞 F) F := by
  obtain ⟨f, hf⟩ := GroundTheory.Global.exists_sub_mem_integralFiniteAdeles (R := 𝓞 F) β
  obtain ⟨m, hm, o, ho⟩ := Formalism.IndefR.Fin.PDB.exists_nat_mul_mem f
  refine ⟨m, hm, ?_⟩
  have e : m • β = m • (β - algebraMap F (Af F) f) + algebraMap F (Af F) ((o : 𝓞 F) : F) := by
    have : ((o : 𝓞 F) : F) = (m : F) * f := ho
    rw [this, map_mul, map_natCast, smul_sub, nsmul_eq_mul, nsmul_eq_mul]
    ring
  rw [e]
  exact add_mem (nsmul_mem hf m) (algebraMap_int_mem o)
end PositivityTheory.ThKW.LatRepA
