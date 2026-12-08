-- Prove2me | solution 1 for GlobalTheory.LatHatStab.putVec_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T01:41:23.092328+00:00
-- url     : https://prove2.me/submissions/5212fd10-0d59-4fd0-a985-c1070e048ffc

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAtAlt
import Definitions.hex_b8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaIsotropicStabilizerInertPlace
import Definitions.hex_4e.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalStabilizerPreservesAdelicLattice
import Theorems.hex_76.hex_69.Thm_GlobalTheory_LatHatStab_putAt_tmul
import Theorems.hex_19.hex_61.Thm_GlobalTheory_LatHatStab_smul_incV
import Theorems.hex_38.hex_5f.Thm_GlobalTheory_LatHatStab_evI_finToAd
import Theorems.hex_e8.hex_18.Thm_GlobalTheory_LatHatStab_gen_mem
import Theorems.hex_2c.hex_63.Thm_GlobalTheory_LatHatStab_single_int
import Theorems.hex_6b.hex_4e.Thm_GlobalTheory_SnMass_Inhab_single_int


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
noncomputable section
open GlobalTheory GlobalTheory.LatHatStab
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.LatHatStab
theorem _root_.solution {n : ℕ} (X : Spc F E n) (v : Pl F) {y : Fin n → Fv F v ⊗[F] E} (hy : y ∈ latLoc F X.L v) :
    (fun i => putAt v (y i)) ∈ latHat X := by
  refine latLoc_induction (p := fun y => (fun i => putAt v (y i)) ∈ latHat X) (fun b hb x hx => ?_) ?_ ?_ ?_ hy
  · have e : (fun i => putAt v (b ⊗ₜ[F] x i)) = finToAd (singleFin v b) • incV F x := funext fun i => by
      rw [smul_incV, putAt_tmul]
    rw [e]
    exact gen_mem X (evI_finToAd _) (fun u => single_int v u hb) hx
  · have e : (fun i => putAt v ((0 : Fin n → Fv F v ⊗[F] E) i)) = 0 := funext fun i => map_zero _
    rw [e]; exact zero_mem _
  · intro y z hy hz
    have e : (fun i => putAt v ((y + z) i)) = (fun i => putAt v (y i)) + fun i => putAt v (z i) :=
      funext fun i => map_add _ _ _
    rw [e]; exact add_mem hy hz
  · intro y hy
    have e : (fun i => putAt v ((-y) i)) = -fun i => putAt v (y i) := funext fun i => map_neg _ _
    rw [e]; exact neg_mem hy
end GlobalTheory.LatHatStab
