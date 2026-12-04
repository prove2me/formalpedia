-- Prove2me | solution 1 for GlobalTheory.AdIsom.hA_mA_mA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T18:29:36.225639+00:00
-- url     : https://prove2.me/submissions/c5c13948-ebad-4628-9734-e41dab9fce22

import Mathlib
import Definitions.hex_c1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatIffOfSelfDual
import Definitions.hex_e8.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatGlueLatIffDual
import Theorems.hex_45.hex_4d.Thm_GlobalTheory_AdIsom_adelic_induction
import Theorems.hex_92.hex_02.Thm_GlobalTheory_AdIsom_hA_zero_left
import Theorems.hex_5f.hex_a3.Thm_GlobalTheory_AdIsom_hA_zero_right
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_9c.hex_c7.Thm_GlobalTheory_AdIsom_hA_add_left
import Theorems.hex_16.hex_90.Thm_GlobalTheory_AdIsom_hA_add_right
import Theorems.hex_e8.hex_6e.Thm_GlobalTheory_AdIsom_hA_smul_left
import Theorems.hex_11.hex_62.Thm_GlobalTheory_AdIsom_hA_smul_right
import Theorems.hex_7c.hex_45.Thm_GlobalTheory_AdIsom_hA_vA
import Theorems.hex_3c.hex_c3.Thm_GlobalTheory_AdIsom_mA_mulVec_vA
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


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
variable {Y X : HSp D} {ι : X.V →ₗ[D.host.E] Y.V} {z : Y.V} {u : D.what₂.Word}
namespace GlobalTheory.AdIsom
theorem _root_.solution (h : HSpace.IsIsomEmb X Y ι) (x x' : Fin X.rank → EAf D) :
    hA Y (mA Y X ι *ᵥ x) (mA Y X ι *ᵥ x') = hA X x x' := by
  induction x using adelic_induction with
  | h1 x =>
    induction x' using adelic_induction with
    | h1 x' => rw [mA_mulVec_vA, mA_mulVec_vA, hA_vA, hA_vA, HSpace.hD, HSpace.hD, h]
    | h0 => rw [mulVec_zero, hA_zero_right, hA_zero_right]
    | hadd a b ha hb => rw [mulVec_add, hA_add_right, hA_add_right, ha, hb]
    | hsm c a ha => rw [mulVec_smul, hA_smul_right, hA_smul_right, ha]
  | h0 => rw [mulVec_zero, hA_zero_left, hA_zero_left]
  | hadd a b ha hb => rw [mulVec_add, hA_add_left, hA_add_left, ha, hb]
  | hsm c a ha => rw [mulVec_smul, hA_smul_left, hA_smul_left, ha]
end GlobalTheory.AdIsom
