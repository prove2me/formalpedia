-- Prove2me | solution 1 for Formalism.L2.Col.attDisc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-09T20:37:46.579394+00:00
-- url     : https://prove2.me/submissions/08f579a2-6bd7-4725-a937-3474c90439d8

import Definitions.hex_30.hex_59.Def_Formalism_LocalToGlobal_Columns_HermitianFormLastCoordinateUniformizerVectorSelf
import Definitions.hex_3b.hex_b5.Def_Formalism_LocalToGlobal_Columns_TiedLv
import Definitions.hex_64.hex_71.Def_Formalism_LocalToGlobal_Columns_TiedHDisc
import Theorems.hex_da.hex_dc.Thm_Formalism_L2_Col_hd_Lsh_quot
import Theorems.hex_38.hex_62.Thm_Formalism_L2_Col_hd_transport
import Theorems.hex_f8.hex_fd.Thm_Formalism_L2_Col_hd_Ld_eq
import Theorems.hex_60.hex_93.Thm_Formalism_L2_Col_basePi_of_ok
import Theorems.hex_de.hex_fc.Thm_Formalism_L2_Col_clsCrd_eq
import Theorems.hex_b7.hex_a1.Thm_Formalism_L2_Col_moveHyp_of_ok


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {d : ColDat} (a : ColArgs d)
namespace Formalism.L2.Col
theorem _root_.solution (hS : SpStd d.toColBase) (u : d.what₂.Word) : AtTDisc (d.colRec a) u := by
  intro i hi c
  obtain ⟨e1⟩ := hd_Lsh_quot (d.repr u i c) (basePi_of_ok d.hX d.hPr u) (d.hPr.piT_norm u)
    (fun P Q => (moveHyp_of_ok d.hPr u P).st Q)
  obtain ⟨e0⟩ := hd_transport ((CF.crdN (d.colRec a) i hi).restrictScalars (𝓞 d.host.E))
    (CH.Ld (d.colRec a) u i c) ((d.colRec a).clsLat u i c) (d.repr u i c).1.Lsh (d.repr u i c).1.L
    (fun x => by
      have h := hx_mem_Ld (D := d.colRec a) u i hi c x
      rw [hd_Ld_eq a hS u i hi c] at h
      exact h)
    (fun x => by
      have h := hx_mem_map (D := d.colRec a) hi ((d.colRec a).clsLat u i c) x
      rw [← hx_clsCrd, clsCrd_eq a u i hi c] at h
      exact h)
  exact ⟨e0.trans e1⟩
end Formalism.L2.Col
