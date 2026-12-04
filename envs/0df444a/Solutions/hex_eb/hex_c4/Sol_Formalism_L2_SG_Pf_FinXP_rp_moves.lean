-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FinXP.rp_moves
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:18:43.543201+00:00
-- url     : https://prove2.me/submissions/073f6af0-5e81-4b3d-bb89-11ca1a069c7b

import Mathlib
import Definitions.hex_35.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_XLeSpanEXLam
import Definitions.hex_c9.hex_b4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_PairTiesPf
import Theorems.hex_81.hex_aa.Thm_Formalism_L2_SG_Pf_FinXP_mv_spec
import Theorems.hex_a3.hex_b6.Thm_Formalism_L2_SG_Pf_FinXP_rp_data
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_26.hex_53.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_symm_8d5f0ee26747
import Theorems.hex_39.hex_c4.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_trans_9a77edd08c59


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
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D} {Y : Full X} {u u' : D.what₂.Word}
open Formalism.L2.SG.TermTieOf
namespace Formalism.L2.SG.Pf.FinXP
theorem _root_.solution (q : RP Y u u') :
    ∃ n₁ n₂ m₁ m₂ : (VS D).V ≃ₗ[D.host.E] (VS D).V,
      n₁ ∈ NLam q.l1.lam (lf D (X.Fu u)) ∧ n₂ ∈ NLam q.l1.lam (lf D (X.Fu u)) ∧
      m₁ ∈ NLam q.l1.lam q.l1.frame ∧ m₂ ∈ NLam q.l1.lam q.l2.frame ∧
      (∀ a, frame (repF q.1.1) a = n₁ (m₁ (frame q.l1.frame a))) ∧ (repF q.1.1).zt = n₁ (m₁ q.l1.frame.zt) ∧
      (∀ a, frame (repF q.1.2) a = n₂ (m₂ (frame q.l2.frame a))) ∧ (repF q.1.2).zt = n₂ (m₂ q.l2.frame.zt) ∧
      Bof q = n₂ * m₂ * (q.l2.lin * q.l1.lin⁻¹) * 1 * m₁⁻¹ * n₁⁻¹ ∧
      q.1.1.lam = q.l1.lam ∧ q.l1.lam = q.l2.lam ∧ q.l1.lam' = q.l2.lam' ∧
      rowOf Y.TR (Y.cs u) (Y.cs u') q.l1 = rowOf Y.TR (Y.cs u) (Y.cs u') q.l2 := by
  obtain ⟨h1, h2, hr⟩ := rp_data q
  obtain ⟨e1, n₁, hn₁, m₁, hm₁, hf₁, hz₁, hmv₁⟩ := mv_spec h1
  obtain ⟨e2, n₂, hn₂, m₂, hm₂, hf₂, hz₂, hmv₂⟩ := mv_spec h2
  have hl : q.l1.lam = q.l2.lam := congrArg (fun r => r.1.1) hr
  have hl' : q.l1.lam' = q.l2.lam' := congrArg (fun r => r.2.1.1) hr
  have E1 : q.1.1.lam = q.l1.lam := e1.symm
  have E2 : q.1.2.lam = q.l1.lam := e2.symm.trans hl.symm
  refine ⟨n₁, n₂, m₁, m₂, E1 ▸ hn₁, E2 ▸ hn₂, E1 ▸ hm₁, E2 ▸ hm₂, hf₁, hz₁, hf₂, hz₂, ?_, E1, hl, hl', hr⟩
  unfold Bof
  rw [hmv₁, hmv₂]
  group
end Formalism.L2.SG.Pf.FinXP
