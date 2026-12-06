-- Prove2me | solution 2 for GlobalTheory.SplitIndexLocal.mem_iff_coords
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T20:43:38.647168+00:00
-- url     : https://prove2.me/submissions/c2600644-206c-4fad-b433-19dd41917f1b

import Mathlib
import Definitions.hex_b1.hex_75.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdjFormula
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_25.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemHyperspecialIffGIntOfSuppAtSplit
import Definitions.hex_89.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GramMulInv
import Definitions.hex_39.hex_34.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeIndexSplitPlaceEqProductLocal
import Theorems.hex_ca.hex_2d.Thm_GlobalTheory_SplitIndexLocal_finV_apply
import Theorems.hex_8a.hex_fd.Thm_GlobalTheory_SplitIndexLocal_coords_int
import Theorems.hex_e7.hex_5d.Thm_GlobalTheory_AdelicLatMove_gram_mul_inv
import Theorems.hex_58.hex_ea.Thm_GlobalTheory_AdelicLatMove_mt_mul
import Theorems.hex_87.hex_fb.Thm_GlobalTheory_AdelicLatMove_mt_one
import Theorems.hex_bc.hex_89.Thm_GlobalTheory_OrientedAdjoint_gram_mul_inv
import Theorems.hex_ea.hex_49.Thm_GlobalTheory_SplitHecke_Stab_idem_mul_mem
import Theorems.hex_df.hex_2d.Thm_GlobalTheory_SplitHecke_Stab_split_move
import Theorems.hex_b6.hex_6b.Thm_GlobalTheory_SplitScalar_isSplitIdem_conj
import Theorems.hex_d6.hex_03.Thm_P2M_Formalism_DivisionValues_FinitelyNonzeroLinear_map_mulVec__22fb7428e0b1
import Theorems.hex_32.hex_ba.Thm_P2M_GlobalTheory_SplitHecke_Stab_map_mulVec__e63c6abca243


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.NTheta IsDedekindDomain NumberField Matrix GlobalTheory.SplitHecke GlobalTheory.RawLift
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
noncomputable section
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.SplitIndexLocal
open GlobalTheory.SplitHecke.Stab
open GlobalTheory.AdelicLatMove (mt_mul mt_one gram_mul_inv)
variable {D : D7} {e : AE D} {v : HeightOneSpectrum (𝓞 D.host.F)} {π : AE D →+* Fv D.host.F v} {W : HSp D}
  {β : GL (Fin W.rank) (Fv D.host.F v)}
namespace GlobalTheory.SplitIndexLocal
theorem _root_.solution (he : IsSplitIdem D e) (hβ : Frame W e π β)
    (hd : ∀ y : Fin W.rank → AE D, (fun i => finPart D (cA D e * y i)) ∈ LamHat W ↔ ∀ j, IsInt (Ov D v)
      (((fun i => π (cA D (y i))) ᵥ* ((W.gram.map fun a => π (incA D a)) * β.1)) j))
    {g' : GA D W} (hg' : SuppAt e W g') {y : Fin W.rank → AE D} (hy : finV D W.rank y ∈ LamHat W) :
    finV D W.rank (mt W g' *ᵥ y) ∈ LamHat W ↔
      (∀ i, IsInt (Ov D v) (coordA π β (mt W g' *ᵥ y) i)) ∧ (∀ i, IsInt (Ov D v) (coordB W π β (mt W g' *ᵥ y) i)) := by
  refine ⟨coords_int he hβ hd, fun ⟨hA, hB⟩ => ?_⟩
  have he' := GlobalTheory.SplitScalar.isSplitIdem_conj he
  have hs := split_move (finPart D) e (cA D e) (mt W g') hg' y
  rw [← map_mulVec'] at hs
  rw [finV_apply, hs]
  exact add_mem (add_mem ((hβ _).2 hA) ((hd _).2 hB))
    (sub_mem (sub_mem hy (idem_mul_mem W he.1 hy)) (idem_mul_mem W he'.1 hy))
end GlobalTheory.SplitIndexLocal
