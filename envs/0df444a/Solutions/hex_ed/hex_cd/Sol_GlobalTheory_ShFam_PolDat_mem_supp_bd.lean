-- Prove2me | solution 1 for GlobalTheory.ShFam.PolDat.mem_supp_bd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T04:40:10.328476+00:00
-- url     : https://prove2.me/submissions/c35adcd3-b07e-49d7-99d0-9402f6702f9e

import Mathlib
import Definitions.hex_1c.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueLiesUnder
import Definitions.hex_c5.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ToroidalCompactificationData
import Definitions.hex_a6.hex_91.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousAndSmul
import Definitions.hex_14.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemSupportBDIff
import Theorems.hex_15.hex_48.Thm_GlobalTheory_ShFam_eff_bdPull
import Theorems.hex_88.hex_ec.Thm_GlobalTheory_ShFam_mem_supp_bdPull
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_31.hex_f7.Thm_GlobalTheory_Cartier_CartierDiv_Eff_mem_supp_iff
import Theorems.hex_44.hex_75.Thm_GlobalTheory_Cartier_CartierDiv_IsEqn_mem_supp_iff
import Theorems.hex_c8.hex_79.Thm_GlobalTheory_Cartier_CartierDiv_IsEqn_nsmul
import Theorems.hex_2c.hex_75.Thm_GlobalTheory_Cartier_CartierDiv_eff_iff
import Theorems.hex_6c.hex_f1.Thm_GlobalTheory_ChowHt_IsChowFormCycle_nsmul
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_ee.hex_70.Thm_GlobalTheory_ProjVar_Var_nef_nsmul
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_22.hex_2b.Thm_GlobalTheory_VolBasic_Eff_nsmul
import Theorems.hex_bd.hex_fb.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_nsmul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Filter Topology
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.ChernReg
open scoped TensorProduct
open GlobalTheory GlobalTheory.ShFam
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {s : FinalTheorems S κ} (Φ : s.Flag)
variable {Φ} (hm : ∀ k, Mets (Φ.C k) (cxSt D.what₂.LL)) (h0 : RefMets Φ)
open GlobalTheory.ShFam.PolDat
variable {hm h0} (P : PolDat s Φ hm h0)
namespace GlobalTheory.ShFam.PolDat
theorem _root_.solution (k : s.Comp) (y : (Φ.C k).Y.X) : y ∈ (P.bd k).supp ↔ (Φ.C k).π y ∈ genBd s.T.Z := by
  obtain ⟨g, hg⟩ := (bdPull Φ k).exists_isEqn y
  obtain ⟨r, hr⟩ := CartierDiv.eff_iff.1 (eff_bdPull Φ k) y g hg
  rw [← mem_supp_bdPull, hg.mem_supp_iff, bd, (hg.nsmul _).mem_supp_iff, Units.val_pow_eq_pow_val, ← hr, ← map_pow]
  have e (a : (Φ.C k).Y.X.presheaf.stalk y) : UnitAt y (algebraMap _ (Φ.C k).Y.X.functionField a) ↔ IsUnit a :=
    ⟨fun ⟨_, hb, e⟩ => IsFractionRing.injective _ (Φ.C k).Y.X.functionField e ▸ hb, fun h => ⟨a, h, rfl⟩⟩
  rw [e, e, isUnit_pow_iff P.b_pos.ne']
end GlobalTheory.ShFam.PolDat
