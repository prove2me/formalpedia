-- Prove2me | solution 1 for Formalism.L2.SG.KappaOffDiagonal.one_le_index_of_relevant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T20:52:16.865276+00:00
-- url     : https://prove2.me/submissions/d264f6a7-2662-4114-80f8-637ba1e35b52

import Mathlib
import Definitions.hex_d7.hex_d3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RelevantSetZeroGNotIdentity
import Definitions.hex_eb.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_IdentityCellAdmissibleOfNormalisation
import Definitions.hex_f8.hex_de.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IsIdentityOfEqualFlags
import Theorems.hex_4f.hex_c1.Thm_Formalism_L2_SG_KappaOffDiagonal_isIdentity_of_equal_flags
import Theorems.hex_dd.hex_c9.Thm_Formalism_HermitianLatticeCounting_Final_S6_nFJZero
import Theorems.hex_cc.hex_72.Thm_Formalism_L2_SG_KappaOffDiagonal_exists_nfFull_of_relevant_of_G_eq_zero
import Theorems.hex_bc.hex_22.Thm_Formalism_L2_SG_KappaOffDiagonal_index_eq_normalForm
import Theorems.hex_25.hex_e0.Thm_Formalism_L2_SG_KappaOffDiagonal_relRepC
import Theorems.hex_a5.hex_d7.Thm_Formalism_L2_SG_KappaOffDiagonal_relevantSet_zeroG_not_identity
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_1c.hex_07.Thm_Formalism_MainNotions_KappaEndpoints_nf_X
import Theorems.hex_d3.hex_39.Thm_Formalism_MainNotions_KappaEndpoints_nf_X_eq
import Theorems.hex_e4.hex_9d.Thm_Formalism_MainNotions_KappaEndpoints_nf_Xa
import Theorems.hex_2c.hex_e1.Thm_Formalism_MainNotions_KappaEndpoints_nf_Xplus_eq
import Theorems.hex_6c.hex_57.Thm_Formalism_MainNotions_KappaEndpoints_normal_form_z_eq
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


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
open MeasureTheory NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting
  Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.MainNotions.S.Cnt Formalism.MainNotions.KappaEndpoints Formalism.MainNotions.LatticeGluingRadicals
  Formalism.MainNotions.BridgeLemma
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.KappaOffDiagonal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D}
namespace Formalism.L2.SG.KappaOffDiagonal
theorem _root_.solution (hTg : ∀ u : D.what₂.Word, (D.mem u).A.T ≠ D.host.g 0 ∧ (D.mem u).A.T ≠ D.host.g 1)
    (Y : Full X) {u : D.what₂.Word} (t : GTu Y u) (ht : t ∈ relSet Y u) : 1 ≤ jT t := by
  obtain ⟨hr, hG, hid⟩ := relevantSet_zeroG_not_identity ht
  obtain ⟨j, hj, c, hN⟩ := exists_nfFull_of_relevant_of_G_eq_zero Y t hr hG
  rw [index_eq_normalForm t hN]
  by_contra hj0
  have hj0 : j = 0 := by omega
  subst hj0
  obtain ⟨k1, -, k3⟩ := Formalism.HermitianLatticeCounting.Final.S6.nFJZero _ _ _ _ _ _ c hN.1
  have hXa : ∀ a, (frq X t.rep).fl.Xa a = (lf D (X.Fu u)).fl.Xa a := fun a => by
    have h := k1 a
    rwa [nf_Xa, nf_Xa] at h
  rw [nf_X, normal_form_z_eq, normal_form_z_eq] at k3
  have hXp : (frq X t.rep).fl.Xplus = (lf D (X.Fu u)).fl.Xplus :=
    nf_Xplus_eq _ _ (by rw [nf_X_eq, nf_X_eq]; exact hXa _) c hN.1.1 k3
  exact hid (isIdentity_of_equal_flags hTg Y t hXa hXp (relRepC D X Y u u t hr hG).1)
end Formalism.L2.SG.KappaOffDiagonal
