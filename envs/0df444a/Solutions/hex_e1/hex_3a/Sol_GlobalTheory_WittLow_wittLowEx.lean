-- Prove2me | solution 1 for GlobalTheory.WittLow.wittLowEx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T08:22:01.566677+00:00
-- url     : https://prove2.me/submissions/1d4754ab-394e-41ee-9a2d-fa304b78d506

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_6e.hex_dc.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SignatureConjugationInvariant
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_64.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChainWideTwistTransport
import Definitions.hex_fc.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinrankOrth
import Theorems.hex_bb.hex_19.Thm_GlobalTheory_WittLow_exists_lower
import Theorems.hex_dd.hex_43.Thm_GlobalTheory_WittLow_exists_sig
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_a9.hex_a1.Thm_GlobalTheory_BesselCompare_eMat_surj
import Theorems.hex_a1.hex_e1.Thm_P2M_Formalism_BasicNotions_Examples__star_isIntegral_8bceb60418dc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.WittLow
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.WittLow
theorem _root_.solution : ∀ D : D7, WittLowEx D := by
  rintro D V i ⟨C, hC⟩
  obtain ⟨e, rfl⟩ := GlobalTheory.BesselCompare.eMat_surj V C
  have he : LinearIndependent D.host.E e :=
    LinearIndependent.of_comp V.frame.equivFun.toLinearMap hC.1
  have hiso : ∀ a b, V.hT (e a) (e b) = 0 := fun a b => by
    rw [← GlobalTheory.BesselCompare.cT_mul, hC.2]; rfl
  obtain ⟨V', ι, h1, h2, h3⟩ := exists_lower Examples₂.star_isIntegral V e he hiso
  choose s hs using exists_sig (D := D) V'
  refine ⟨{ V' with sig := s }, ⟨h1, ι, h2, _, hC, ?_⟩, hs⟩
  refine Matrix.ext fun a b => ?_
  rw [GlobalTheory.BesselCompare.frameMat_eq, GlobalTheory.BesselCompare.cT_mul]
  exact h3 _ _
end GlobalTheory.WittLow
