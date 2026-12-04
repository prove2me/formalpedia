-- Prove2me | solution 1 for GlobalTheory.RMeasAll.rMeasEx_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:14:23.202582+00:00
-- url     : https://prove2.me/submissions/1f40ebb3-1cc4-42f7-90fb-b2b7fc656f4f

import Definitions.hex_dd.hex_2a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LoopBCovN
import Definitions.hex_6f.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsRootHaar
import Definitions.hex_54.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RMeasExAll
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_6e.hex_41.Thm_GlobalTheory_Amp_RootQuot_exists_rMeas
import Theorems.hex_2d.hex_4e.Thm_GlobalTheory_Amp_StabHaar_TopC_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open Matrix MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.PackageTie2 Formalism.L2.SG.TermTieOf Formalism.L2.SG.LocWSOf Formalism.L2.SG.LoopTerm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RMeasAll
namespace GlobalTheory.RMeasAll
theorem _root_.solution : ∀ (D : D7) (X : HidaSetting D) (Y : Full X) (hF : FinX Y) (hI : SIso D.s (sOf hF)) (C : Choice X 1) (u u' : D.what₂.Word), (∀ τ, GoodW D τ u u' 1 (locW C u u' τ)) → RMeasEx hI C u u' := by
  intro D X Y hF hI C u u' hW t hG hr τ
  obtain ⟨_, _, h3, h4, h5, h6, h7, _⟩ := hW τ
  have hTu : 0 < Formalism.MainNotions.S.Tr D u := Nat.cast_pos.2 (D.mem u).A.T_prime.pos
  have hTu' : 0 < Formalism.MainNotions.S.Tr D u' := Nat.cast_pos.2 (D.mem u').A.T_prime.pos
  obtain ⟨p, hp⟩ := Formalism.L2.SG.LoopTerm.relPtEx_holds hI C u u' t hG hr τ
  exact GlobalTheory.Amp.RootQuot.exists_rMeas D (locW C u u' τ) _ p h3 h4 (by rw [h5]; exact hTu) (by rw [h6]; exact hTu') h7 hp
end GlobalTheory.RMeasAll
