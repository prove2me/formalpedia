-- Prove2me | solution 1 for Formalism.L2.SG.Pf.KppLoc.rv_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T03:19:44.860481+00:00
-- url     : https://prove2.me/submissions/bbb9bb53-ac07-4ca1-8449-46b516af2ca2

import Mathlib
import Definitions.hex_6c.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_KppLoc
import Definitions.hex_07.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_KppLocG
import Theorems.hex_0f.hex_cb.Thm_Formalism_L2_SG_Pf_KppLoc_rv_rv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.KppLoc
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Pf.RowDictPf PIW.AdelClassFin Formalism.L2.SG.Pf.RedBasicsPf
  Formalism.L2.SG.Pf.unitaryCongruence Formalism.L2.SG.Pf.AllRowsRedKerA Formalism.L2.SG.Pf.KppRedW Formalism.L2.SG.Pf.KppFrameW Formalism.L2.SG.Pf.KppIdx
namespace Formalism.L2.SG.Pf.KppLoc
theorem _root_.solution {n : ℕ} {a b : Fin n} : rv a = rv b ↔ a = b :=
  ⟨fun h => by rw [← rv_rv a, h, rv_rv], fun h => h ▸ rfl⟩
end Formalism.L2.SG.Pf.KppLoc
