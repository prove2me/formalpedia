-- Prove2me | solution 1 for GlobalTheory.AdIsom.sameAt_of_isBasisAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:12:06.808104+00:00
-- url     : https://prove2.me/submissions/c926f578-4a57-42e3-93b5-a5b4fe29944b

import Mathlib
import Definitions.hex_c1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatIffOfSelfDual
import Definitions.hex_94.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsGLOfIsVecBasisAt
import Theorems.hex_34.hex_ff.Thm_GlobalTheory_AdIsom_SameAt_symm
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_3b.hex_e9.Thm_GlobalTheory_AdIsom_eq_idem
import Theorems.hex_93.hex_15.Thm_GlobalTheory_AdIsom_idem_mul_self
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Lev Formalism.IndefR.Links
open Formalism.IndefR.Datum (IsSelfDualC)
open scoped TensorProduct nonZeroDivisors
open GlobalTheory GlobalTheory.AdIsom
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.FlatSpaceComponents
open GlobalTheory.StdFrames hiding OA
open GlobalTheory.IdemSupport (cP cO)
open GlobalTheory.NormSum.AdLattice (lat)
variable {D : D7}
namespace GlobalTheory.AdIsom
theorem _root_.solution {V : HSp D} {w : Pl D.host.E} {Λ Λ' : Lat V} {n : ℕ}
    {B : Matrix (Fin V.rank) (Fin n) (EAf D)} (h : IsBasisAt V w Λ B) (h' : IsBasisAt V w Λ' B) : SameAt w Λ Λ' := by
  obtain ⟨-, e, he, -, h⟩ := h
  obtain ⟨-, e', he', -, h'⟩ := h'
  obtain rfl := eq_idem he
  obtain rfl := eq_idem he'
  intro y
  have h1 : idem w • idem w • y = idem w • y := by rw [smul_smul, idem_mul_self]
  have := (h (idem w • y)).trans (h' _).symm
  exact ⟨fun hy => (this.1 ⟨hy, h1⟩).1, fun hy => (this.2 ⟨hy, h1⟩).1⟩
end GlobalTheory.AdIsom
