-- Prove2me | solution 1 for Formalism.L2.Col.ctl_TL_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T06:39:26.928058+00:00
-- url     : https://prove2.me/submissions/17869805-a15c-4011-91ee-d9c4d2a19ade

import Definitions.hex_51.hex_75.Def_Formalism_LocalToGlobal_Columns_LastRowColLevSym
import Definitions.hex_ef.hex_01.Def_Formalism_LocalToGlobal_Columns_ReductionExistsInLatticeStabilizerHolds
import Definitions.hex_3b.hex_d1.Def_Formalism_LocalToGlobal_Columns_StdBasisFlagSubmoduleOfBlockTriangular
import Definitions.hex_c9.hex_43.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_SymLevEnt
import Definitions.hex_ab.hex_e3.Def_Formalism_LocalToGlobal_Columns_RecLevelSymF
import Definitions.hex_59.hex_11.Def_Formalism_LocalToGlobal_Columns_TiedGlMat
import Definitions.hex_77.hex_01.Def_Formalism_LocalToGlobal_Columns_ChainTopLaw
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {κ : Type} [CommRing κ]
namespace Formalism.L2.Col
theorem _root_.solution {N' k r t m rS : ℕ} (h : r ≤ N' + 1) (h' : r ≤ N') {M : GL (Fin (N' + 1)) κ}
    (hMJ : M ∈ HJsym κ (N' + 1) k r t m rS h)
    (hM : ∀ p : Fin N', (M : Matrix (Fin (N' + 1)) (Fin (N' + 1)) κ) (Fin.castSucc p) (Fin.last N') = 0)
    (hM' : ∀ p : Fin N', ((M⁻¹ : GL (Fin (N' + 1)) κ) : Matrix (Fin (N' + 1)) (Fin (N' + 1)) κ) (Fin.castSucc p) (Fin.last N') = 0) :
    ctlTLGL M hM hM' ∈ HJsym κ N' k r t m rS h' := by
  unfold HJsym HPar HPsymF blockUT blk0 at hMJ ⊢
  obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.mp hMJ
  have hb : ((y : GL (Fin (N' + 1)) κ) : Matrix (Fin (N' + 1)) (Fin (N' + 1)) κ).BlockTriangular fun i => blkIdx (r :: List.replicate m t) i.1 :=
    y.2
  refine Subgroup.mem_map.mpr ⟨⟨ctlTLGL (y : GL (Fin (N' + 1)) κ) hM hM', ?_⟩, ?_, rfl⟩
  · show (ctlTL ((y : GL (Fin (N' + 1)) κ) : Matrix (Fin (N' + 1)) (Fin (N' + 1)) κ)).BlockTriangular fun i => blkIdx (r :: List.replicate m t) i.1
    intro p s hlt
    exact hb (i := Fin.castSucc p) (j := Fin.castSucc s) hlt
  · rw [Subgroup.mem_comap] at hy ⊢
    convert hy using 1
    apply Units.ext
    ext i j
    rfl
end Formalism.L2.Col
