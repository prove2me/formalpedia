-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx2.Jet.lev_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T12:14:43.962728+00:00
-- url     : https://prove2.me/submissions/f7c08a1b-d662-467e-893b-00121216625a

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Definitions.hex_45.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WordStatementsAllHold
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_f4.hex_00.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Interlace
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Theorems.hex_8f.hex_3a.Thm_Formalism_FourierDecayAlt_P_MAx2_Jet_diag_mem
import Theorems.hex_61.hex_3e.Thm_Formalism_FourierDecayAlt_P_MAx2_Jet_gen_mem
import Theorems.hex_ba.hex_0f.Thm_Formalism_FourierDecayAlt_P_MAx2_Jet_sc_mem
import Theorems.hex_9d.hex_9c.Thm_Formalism_FourierDecayAlt_P_MAx1_hgi


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx2 Formalism.FourierDecayAlt.P.MAx2.Jet
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr
noncomputable section
variable (P : M.Par)
variable {L : LevelData (A P (DQ P)) P.r} (hL : IsModelLevel P (DQ P) L)
include hL
namespace Formalism.FourierDecayAlt.P.MAx2.Jet
theorem _root_.solution : (∀ l, L.p l ∈ TS P) ∧ (∀ l, L.pb l ∈ TS P) ∧ (∀ l, L.c l ∈ TS P) ∧ (∀ l, L.ci l ∈ TS P) ∧
    (∀ l, L.cb l ∈ TS P) ∧ (∀ l, L.cbi l ∈ TS P) ∧ L.ζ ∈ TS P ∧ L.ζi ∈ TS P ∧ L.ζb ∈ TS P ∧ L.ζbi ∈ TS P ∧
    L.GG ∈ TS P ∧ L.GGi ∈ TS P ∧ L.nab ∈ TS P ∧ L.nabs ∈ TS P := by
  obtain ⟨hp, hpb, hc, hci, hcb, hcbi, hz, hzi, hzb, hzbi, hg, hgi, hn, hns, -⟩ := hL
  have gm : ∀ a ∈ (DQ P).gens P.TT, sc P (DQ P) a ∈ TS P := fun a ha => sc_mem P (gen_mem P ha)
  refine ⟨fun l => ?_, fun l => ?_, fun l => ?_, fun l => ?_, fun l => ?_, fun l => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hp]; exact gm _ (by simp [DAlg.gens])
  · rw [hpb]; exact gm _ (by simp [DAlg.gens])
  · rw [hc]; exact gm _ (by simp [DAlg.gens])
  · rw [hci]; exact gm _ (by simp [DAlg.gens])
  · rw [hcb]; exact gm _ (by simp [DAlg.gens])
  · rw [hcbi]; exact gm _ (by simp [DAlg.gens])
  · rw [hz]; exact gm _ (by simp [DAlg.gens])
  · rw [hzi]; exact gm _ (by simp [DAlg.gens])
  · rw [hzb]; exact gm _ (by simp [DAlg.gens])
  · rw [hzbi]; exact gm _ (by simp [DAlg.gens])
  · rw [hg]; exact gm _ (by simp [DAlg.gens])
  · rw [hgi]; exact gm _ (by simp [DAlg.gens])
  · rw [hn]
    refine diag_mem _ _ fun π => add_mem (gen_mem P (by simp [DAlg.gens])) (Subalgebra.smul_mem _
      (mul_mem (gen_mem P (by simp [DAlg.gens])) (gen_mem P (by simp [DAlg.gens]))) _)
  · rw [hns]
    refine diag_mem _ _ fun π => add_mem (neg_mem (gen_mem P (by simp [DAlg.gens]))) (Subalgebra.smul_mem _
      (mul_mem (gen_mem P (by simp [DAlg.gens])) (gen_mem P (by simp [DAlg.gens]))) _)
end Formalism.FourierDecayAlt.P.MAx2.Jet
