-- Prove2me | solution 1 for Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.formG_scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T01:06:03.087211+00:00
-- url     : https://prove2.me/submissions/83e7f113-2a3d-4c03-ac9d-15ec930a22f2

import Definitions.hex_31.hex_d7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitaryGramLifts_VecMulScCInr
import Definitions.hex_e7.hex_0a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitaryGramLifts_ScPhiSymmApply
import Theorems.hex_31.hex_e1.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_fG_invariant
import Theorems.hex_33.hex_41.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_gramG_scale
import Theorems.hex_a7.hex_65.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_scC_det
import Theorems.hex_e5.hex_cb.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_scPhi_coe


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.L2.SG.LocalCountModules.LocCntCommon
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
variable {E : Type} [CommRing E] {O : Subring E} {cj : E →+* E} {qi : E} {r : ℕ} {T T' α : E}
namespace Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
theorem _root_.solution (h : ScHyp O cj qi T T' α) (Zh : Matrix (Fin (r + 1)) (Fin (r + 1)) E) (Y W : Ix r → O) :
    formG O cj qi (Zh * dlast r α) T T' (scPhi h Y) (scPhi h W) = formG O cj qi Zh T T' Y W := by
  have hu : IsUnit α := ⟨⟨α, cj α, h.αn, by rw [mul_comm]; exact h.αn⟩, rfl⟩
  have hcu : IsUnit (cj α) := ⟨⟨cj α, α, by rw [mul_comm]; exact h.αn, h.αn⟩, rfl⟩
  have e1 : ∀ V : Ix r → O, (fun i => ((scPhi (r := r) h V i : O) : E)) =
      Matrix.vecMul (fun i => (V i : E)) ((scC r α ((α - 1) * qi)).map cj) := fun V => funext (scPhi_coe h V)
  have := fG_invariant cj h.cjcj _ _ (scC r α ((α - 1) * qi))
    (gramG_scale cj qi h.cjcj α T T' h.αn h.qic h.Tc h.T'c Zh) (by rw [scC_det]; exact hu)
    (by rw [show ((scC r α ((α - 1) * qi)).map cj).det = cj (scC r α ((α - 1) * qi)).det from
      (RingHom.map_det cj _).symm, scC_det]; exact hcu) (fun i => (Y i : E)) (fun i => (W i : E))
  rw [← e1, ← e1] at this
  exact this
end Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
