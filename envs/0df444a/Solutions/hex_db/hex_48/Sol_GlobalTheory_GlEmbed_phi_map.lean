-- Prove2me | solution 1 for GlobalTheory.GlEmbed.phi_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T00:14:26.811274+00:00
-- url     : https://prove2.me/submissions/48ef69a1-c5b1-460b-83b2-ff8f5491f44e

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_66.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsGLEmbeddingUnitaryAdelicSplitPlaceBasis
import Theorems.hex_20.hex_0a.Thm_GlobalTheory_GlEmbed_hY
import Theorems.hex_0c.hex_6a.Thm_GlobalTheory_GlEmbed_scal
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl ValuativeRel NumberField
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GlEmbed
variable {A k : Type} [CommRing A] [Field k] {m : Type} [Fintype m] [DecidableEq m]
variable (c : A →+* A) (e : A) (pr : A →+* k) (sec : k →+ A) (J Ji : Matrix m m A)
variable (he : e * e = e) (hef : e * c e = 0) (pr_sec : ∀ a, pr (sec a) = a) (sec_pr : ∀ x, sec (pr x) = e * x)
include he hef pr_sec sec_pr
namespace GlobalTheory.GlEmbed
theorem _root_.solution (G Gi : Matrix m m k) : (phi c e sec J Ji G Gi).map pr = G := by
  obtain ⟨-, hue, huf, huu⟩ := scal c e pr sec he hef pr_sec sec_pr
  have hpe : pr e = 1 := by
    have h1 : sec 1 = e := by rw [← map_one pr, sec_pr, mul_one]
    rw [← h1, pr_sec]
  have hpf : pr (c e) = 0 := by
    have := congrArg pr hef
    rwa [map_mul, map_zero, hpe, one_mul] at this
  have hpu : pr (1 - e - c e) = 0 := by rw [map_sub, map_sub, map_one, hpe, hpf]; ring
  have hYe := hY c e pr sec J Ji he hef pr_sec sec_pr Gi
  ext i j
  have hij : Formalism.UG.cT c (J * Gi.map sec * Ji) i j = c e * Formalism.UG.cT c (J * Gi.map sec * Ji) i j := by
    conv_lhs => rw [← hYe]
    rfl
  unfold phi
  rw [Matrix.map_apply, Matrix.add_apply, Matrix.add_apply, map_add, map_add, hij, Matrix.smul_apply, smul_eq_mul,
    map_mul, map_mul, hpf, hpu, Matrix.map_apply, pr_sec]
  ring
end GlobalTheory.GlEmbed
