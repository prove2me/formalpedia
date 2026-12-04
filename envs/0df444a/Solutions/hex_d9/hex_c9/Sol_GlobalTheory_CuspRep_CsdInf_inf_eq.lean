-- Prove2me | solution 1 for GlobalTheory.CuspRep.CsdInf.inf_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T03:09:02.992167+00:00
-- url     : https://prove2.me/submissions/46403fc8-8e97-41eb-a784-5a0b3c9114bf

import Mathlib
import Definitions.hex_c2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CGTrue
import Definitions.hex_ab.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCsdOfCharOfRes
import Definitions.hex_2f.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharConjSelfDualInfinityInfinitesimalIffFie
import Theorems.hex_1d.hex_0c.Thm_GlobalTheory_CuspRep_NormTriv_infId_pInf
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Host GlobalTheory.CuspRep Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR
open GlobalTheory.FrobDense
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.CsdInf
variable {L : Type} [Field L] [NumberField L] [IsCMField L]
namespace GlobalTheory.CuspRep.CsdInf
theorem _root_.solution (χ : HChar L) (k : Lˣ) :
    χ.inf k = chiInf χ (Units.map (pInf L).toMonoidHom (diagUnits L k)) := by
  rw [HChar.inf, chiInf, MonoidHom.comp_apply, MonoidHom.comp_apply, NormTriv.infId_pInf, infDiag, MonoidHom.finsetProd_apply]
  rfl
end GlobalTheory.CuspRep.CsdInf
