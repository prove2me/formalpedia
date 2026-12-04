-- Prove2me | solution 1 for Formalism.L2.SG.AllRowsOf.rowsLab_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:31:42.721486+00:00
-- url     : https://prove2.me/submissions/da35d926-9a31-4295-baec-6597d318b0b6

import Mathlib
import Definitions.hex_17.hex_f6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowDict
import Definitions.hex_e7.hex_c6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RowDictPf
import Definitions.hex_b1.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArithmeticCylinders
import Definitions.hex_00.hex_84.Def_Formalism_SharpRestriction_LevelLetterCocycles_CylinderCountFamily
import Definitions.hex_2e.hex_dd.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_JCountP
import Definitions.hex_1d.hex_9b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BunExists
import Definitions.hex_af.hex_18.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUniUpMul
import Definitions.hex_bc.hex_9e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_AllRowsOf
import Theorems.hex_bc.hex_35.Thm_Formalism_L2_SG_AllRowsOf_exists_lab
import Theorems.hex_ea.hex_68.Thm_Formalism_L2_SG_AllRowsOf_rowsTot_of
import Theorems.hex_37.hex_cf.Thm_Formalism_IrreducibleCountingLemmas_GaloisIrreducibility_monicOf_coeff
import Theorems.hex_19.hex_d6.Thm_Formalism_L2_SG_Pf_RowDictPf_monicOf_coeff
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Polynomial Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.ArithmeticCylinders Formalism.L2.SG.HidaSetting Formalism.L2.SG.RowDict
open scoped InnerProductSpace
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.AllRowsOf
open Formalism.L2.SG.Pf.RowDictPf
variable {D : D7} (X : HidaSetting D)
namespace Formalism.L2.SG.AllRowsOf
theorem _root_.solution (hA : RowsAdd X) (hG : RowsGood X) (hU : EtUniv X) (hT : AutTie D X.B X.pl) : RowsLab X := by
  classical
  have : ∀ k, Fact (D.host.g k).Prime := fun k => ⟨D.host.g_prime k⟩
  have : ∀ k, NeZero (D.host.g k) := fun k => ⟨(D.host.g_prime k).ne_zero⟩
  obtain ⟨hGl, hGg, hGc⟩ := hG
  have hGT : ∀ σ, (fun k => D.nd.lab k (D.what₂.ft σ)) ∈ labT (D := D) := by
    intro σ
    refine Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨fun kv i => (D.nd.lab kv.1 (D.what₂.ft σ) kv.2).coeff i,
      Finset.mem_univ _, ?_⟩, fun k v => hGl σ k v⟩
    funext k v
    exact monicOf_coeff (hGl σ k v).1 (hGl σ k v).2.1
  obtain ⟨lab, inc, hlabT, hcount, hinj, hinc, hgood⟩ :=
    exists_lab (labT (D := D)) (fun t => dimX X {t}) (fun t => D.ntypes.goodTuple t)
      D.what₂.Drows D.what₂.Dall (fun σ => fun k => D.nd.lab k (D.what₂.ft σ)) hGT hGg hGc (rowsTot_of X hA hU hT)
  refine ⟨fun k τ => lab τ k, inc, fun k τ v => (Finset.mem_filter.1 (hlabT τ)).2 k v, fun S => ?_, hinj,
    fun k σ => congrFun (hinc σ) k, fun τ => hgood τ⟩
  rw [hA S]
  exact (hcount S).symm
end Formalism.L2.SG.AllRowsOf
