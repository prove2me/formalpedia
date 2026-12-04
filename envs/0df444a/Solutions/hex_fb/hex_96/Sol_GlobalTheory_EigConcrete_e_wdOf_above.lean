-- Prove2me | solution 1 for GlobalTheory.EigConcrete.e_wdOf_above
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:10:07.980615+00:00
-- url     : https://prove2.me/submissions/5354243d-9aa9-4ab0-95aa-905ad3c0c22f

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_54.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeightRegularOfExt
import Definitions.hex_a5.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ProdRootsOfMonic
import Definitions.hex_c8.hex_99.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ContMapRepIotaOQ
import Definitions.hex_de.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DeRhamGaloisSideIffDeRhamAtLocalEmbedding
import Definitions.hex_f2.hex_af.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FontaineParameterIndependentOfLocalEmbeddingStatement
import Definitions.hex_bd.hex_02.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EWdOfAbove
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_c7.hex_44.Thm_GlobalTheory_DeRhamRead_isdRW_iff_isdRAt
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_44.hex_8a.Thm_GlobalTheory_Published_DeRhamPotSemistable_isPstAt
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_58.hex_bf.Thm_GlobalTheory_T_fontaineParameter_independent_of_localEmbedding


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField
  IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
open Formalism.BasicNotions.Loc GlobalTheory.Pst GlobalTheory.WeilDeligne
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.EigConcrete
set_option maxHeartbeats 1000000
namespace GlobalTheory.EigConcrete
theorem _root_.solution (hB : GlobalTheory.Published.DeRhamPotSemistable) {hL : GlobalTheory.Published.LocalLanglandsGL} {D : D7} (P : Pin hL D)
    (i : D.nd.Loc) (w : PlE D.host) (hw : w ∈ placesOver D.host.E (D.nd.l i)) {b : ℕ}
    (r : G D.host.E D.nd.Om →* GL (Fin b) (Qbar (D.nd.l i)))
    (hr : Continuous (fun g => ((r g : GL (Fin b) (Qbar (D.nd.l i))) : Matrix (Fin b) (Fin b) (Qbar (D.nd.l i)))))
    (hd : D.naut.IsdRW i r w) :
    IsPstAt (D.loc (D.nd.l i)) (D.nbr i w hw) (resDec D.nd.plOm.1 r w) ∧
    P.T.e w (D.naut.wdOf i r w) = wdAt (D.loc (D.nd.l i)) (D.naut.iotaQC i) (D.nbr i w hw) (D.nd.plOm.2 w)
      (D.nbr_ind i w hw) (resDec D.nd.plOm.1 r w) := by
  have hd' : P.wd.IsdRW (D.nd.l i) (D.naut.iotaQC i) r w := (P.wdOf i b r w).2.2.2.1.1 hd
  have pst : ∀ (O : Type) [CommRing O] [Algebra ℤ_[D.nd.l i] O] [TopologicalSpace O]
      (Bw : LocBridge (D.nd.l i) D.host.E D.nd.Om (Dec (F := D.host.E) (D.nd.plOm.1 w)) O), GlobalTheory.Pst.Induces Bw →
      IsPstAt (D.loc (D.nd.l i)) Bw (resDec D.nd.plOm.1 r w) := by
    intro O _ _ _ Bw hj
    exact hB.isPstAt (D.locT (D.nd.l i)) Bw _ (hr.comp continuous_subtype_val)
      ((GlobalTheory.DeRhamRead.isdRW_iff_isdRAt D P.T P.wd (D.nd.l i) (D.naut.iotaQC i) w hw O Bw hj b r hr).1 hd')
  refine ⟨pst _ (D.nbr i w hw) (D.nbr_ind i w hw), ?_⟩
  obtain ⟨L1, B1, j1, e1⟩ := P.wd.above (D.nd.l i) (D.naut.iotaQC i) r w hw
  rw [(P.wdOf i b r w).1, e1]
  exact GlobalTheory.T.fontaineParameter_independent_of_localEmbedding (D.nd.l i) (D.loc (D.nd.l i)) (D.locA (D.nd.l i)) ⟨D.locT (D.nd.l i)⟩ (D.naut.iotaQC i)
    D.host.E D.nd.Om _ w (D.nd.plOm.2 w) _ (D.nd.O i) B1 (D.nbr i w hw) j1 (D.nbr_ind i w hw) b _
    (hr.comp continuous_subtype_val) (pst _ B1 j1) (pst _ (D.nbr i w hw) (D.nbr_ind i w hw))
end GlobalTheory.EigConcrete
