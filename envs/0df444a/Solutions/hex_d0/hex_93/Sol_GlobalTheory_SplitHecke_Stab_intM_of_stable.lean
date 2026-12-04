-- Prove2me | solution 1 for GlobalTheory.SplitHecke.Stab.intM_of_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:37:03.068108+00:00
-- url     : https://prove2.me/submissions/7cbc36ae-d30a-485c-bc7d-cff66c293dc5

import Mathlib
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_09.hex_db.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ConjMemCompletedLatticeIffDualSplitPlaceStatement
import Definitions.hex_73.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSelfDualCLatFrame
import Definitions.hex_48.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemLatOIffExistsActO
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
import Definitions.hex_fd.hex_98.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemRangeOfOneTmulMem
import Definitions.hex_1e.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCoordLattice
import Definitions.hex_25.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemHyperspecialIffGIntOfSuppAtSplit
import Theorems.hex_32.hex_ba.Thm_P2M_GlobalTheory_SplitHecke_Stab_map_mulVec__e63c6abca243
import Theorems.hex_4c.hex_c7.Thm_GlobalTheory_SplitHecke_Stab_finMat_eq
import Theorems.hex_e7.hex_5d.Thm_GlobalTheory_AdelicLatMove_gram_mul_inv
import Theorems.hex_58.hex_ea.Thm_GlobalTheory_AdelicLatMove_mt_mul
import Theorems.hex_87.hex_fb.Thm_GlobalTheory_AdelicLatMove_mt_one
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_9f.hex_52.Thm_GlobalTheory_SplitHecke_intM_one
import Theorems.hex_12.hex_e2.Thm_GlobalTheory_SplitHecke_rho_val


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix GlobalTheory.SplitHecke
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SplitHecke GlobalTheory.SplitHecke.Stab
open GlobalTheory.AdelicLatMove (mt_mul mt_one gram_mul_inv)
variable {D : D7}
variable {e : AE D} {v : HeightOneSpectrum (𝓞 D.host.F)} {π : AE D →+* Fv D.host.F v} {V : HSp D}
  {β : GL (Fin V.rank) (Fv D.host.F v)}
namespace GlobalTheory.SplitHecke.Stab
theorem _root_.solution (hπ : Chart e v π) (hβ : Frame V e π β) {g : GA D V}
    (h : ∀ y ∈ LamHat V, finMat D.sp.cm.sig V.gram g *ᵥ y ∈ LamHat V) : IntM (Ov D v) (rho V π β g).1 := by
  intro i j
  choose y hy using fun k => hπ.1 (β.1 k j)
  have hcol : (fun k => π (y k)) = β.1 *ᵥ Pi.single j 1 := by
    funext k
    rw [hy, Matrix.mulVec_single_one]
    rfl
  have h1 := (hβ y).2 fun k => by
    rw [hcol, Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mulVec_single_one]
    exact intM_one k j
  have h2 := h _ h1
  rw [finMat_eq, ← map_mulVec'] at h2
  have h3 : mt V g *ᵥ (fun k => e * y k) = fun k => e * (mt V g *ᵥ y) k := Matrix.mulVec_smul _ e y
  rw [h3] at h2
  have h4 := (hβ _).1 h2 i
  rw [map_mulVec', hcol, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_single_one] at h4
  rw [rho_val]
  exact h4
end GlobalTheory.SplitHecke.Stab
