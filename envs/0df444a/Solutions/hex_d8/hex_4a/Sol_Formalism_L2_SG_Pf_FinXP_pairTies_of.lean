-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FinXP.pairTies_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:25:04.64377+00:00
-- url     : https://prove2.me/submissions/1b347630-5f42-444c-8698-6698b6532c78

import Mathlib
import Definitions.hex_35.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_XLeSpanEXLam
import Definitions.hex_c9.hex_b4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_PairTiesPf
import Theorems.hex_6c.hex_81.Thm_Formalism_L2_SG_Pf_FinXP_s0_gmap_mapL_conj_eq_s0
import Theorems.hex_eb.hex_df.Thm_Formalism_L2_SG_Pf_FinXP_scal_map
import Theorems.hex_de.hex_73.Thm_Formalism_L2_SG_Pf_FinXP_isPair_map_fwd
import Theorems.hex_f9.hex_4a.Thm_Formalism_L2_SG_Pf_FinXP_representative_s0_eq
import Theorems.hex_b4.hex_7b.Thm_Formalism_L2_SG_Pf_FinXP_rp_scal
import Theorems.hex_83.hex_fb.Thm_Formalism_L2_SG_Pf_FinXP_rp_pair
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_07.hex_a4.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_TTyp_key
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_26.hex_53.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_symm_8d5f0ee26747
import Theorems.hex_39.hex_c4.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_trans_9a77edd08c59
import Theorems.hex_73.hex_94.Thm_PI_ET_HornW_key
import Theorems.hex_eb.hex_f9.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_GN_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.PackageTie2
  Formalism.L2.SG.Full
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FinXP
open Formalism.L2.SG.TermTieOf
set_option maxHeartbeats 800000
namespace Formalism.L2.SG.Pf.FinXP
theorem _root_.solution (hι : IotaRowC) : Formalism.L2.SG.TermTieOf.PairTiesAll := by
  intro D X Y hF W hI
  have hlf : ∀ u, lf D (FlagOfWord W u) = Formalism.L2.SG.Saturated.mapL (W.δ u) (W.isom u) (lf D (X.Fu u)) := fun u => rfl
  have key : ∀ {u u' : D.what₂.Word} (p : D.s.Pair u u'),
      lamOf W hI (D.s.pfst p) = Formalism.HermitianLatticesTheory.gmap (W.δ u) (hI.eP u u' p).1.1.lam ∧
      fl'Of W hI (D.s.pfst p) = Formalism.L2.SG.Saturated.mapL (W.δ u) (W.isom u) (repF (hI.eP u u' p).1.1) ∧
      fl'Of W hI (D.s.psnd p) = Formalism.L2.SG.Saturated.mapL (W.δ u) (W.isom u) (repF (hI.eP u u' p).1.2) ∧
      betaOf W hI p = W.δ u * Bof (hI.eP u u' p) * (W.δ u)⁻¹ := by
    intro u u' p
    have e1 : tc hI (D.s.pfst p) = (hI.eP u u' p).1.1 := hI.pfst p
    have e2 : tc hI (D.s.psnd p) = (hI.eP u u' p).1.2 := hI.psnd p
    refine ⟨?_, ?_, ?_, rfl⟩
    · show Formalism.HermitianLatticesTheory.gmap (W.δ u) (tc hI (D.s.pfst p)).lam = _; rw [e1]
    · show Formalism.L2.SG.Saturated.mapL (W.δ u) (W.isom u) (repF (tc hI (D.s.pfst p))) = _; rw [e1]
    · show Formalism.L2.SG.Saturated.mapL (W.δ u) (W.isom u) (repF (tc hI (D.s.psnd p))) = _; rw [e2]
  refine ⟨fun {u u'} p => ?_, fun {u u'} p => ?_, fun {u u'} p _ => ?_⟩
  · obtain ⟨k1, k2, k3, k4⟩ := key p
    rw [k1, k2, k3, k4, hlf]
    exact isPair_map_fwd (W.δ u) (Bof (hI.eP u u' p)) (W.isom u) (gS D) (rp_pair hι (hI.eP u u' p))
  · obtain ⟨k1, k2, k3, k4⟩ := key p
    rw [k1, k2, k3, k4, hlf, hI.s0 p]
    exact (representative_s0_eq (hI.eP u u' p)).symm.trans (s0_gmap_mapL_conj_eq_s0 (W.δ u) (Bof (hI.eP u u' p)) (W.isom u) D.R.k).symm
  · obtain ⟨k1, k2, k3, k4⟩ := key p
    rw [k1, k2, k3, k4, hlf, hI.scalarPair p]
    exact (rp_scal (hI.eP u u' p)).symm.trans (scal_map (W.δ u) (Bof (hI.eP u u' p)) (W.isom u)).symm
end Formalism.L2.SG.Pf.FinXP
