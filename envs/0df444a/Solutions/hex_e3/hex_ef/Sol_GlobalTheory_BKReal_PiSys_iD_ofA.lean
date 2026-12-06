-- Prove2me | solution 1 for GlobalTheory.BKReal.PiSys.iD_ofA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:29:34.255018+00:00
-- url     : https://prove2.me/submissions/8d48dadc-c0e9-47ad-8185-b0defeeb6dd5

import Mathlib
import Definitions.hex_6c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsSumMonomialAdd
import Definitions.hex_f5.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRPlusFiltrationEqFontaineXiPow
import Definitions.hex_7f.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCanonicalAcrisToBdRPlus
import Definitions.hex_ca.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CanonicalAcrisToBdRPlusUniqueEquivariantApprox
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_55.hex_90.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CrisToODToOCr
import Theorems.hex_42.hex_34.Thm_GlobalTheory_BKReal_PiSys_iHat_ofA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK
open scoped Formalism.Per
open GlobalTheory GlobalTheory.BKReal
variable {l : ℕ} [hl : Fact l.Prime]
variable {a : ℕ} [NeZero a] {O : Type} [CommRing O] [Algebra ℤ_[l] O] (t : Wq l a →ₐ[ℤ_[l]] O)
open GlobalTheory.BKReal.PiSys
variable [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O] {e : ℕ} [NeZero e] (O) (K : Type) [NormedField K]
  [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] [NormedAlgebra ℚ_[l] K] (ϖ : PiSys l e)
variable {O}
namespace GlobalTheory.BKReal.PiSys
theorem _root_.solution (f : ZMod a → A O K) : ϖ.iD t K (fun τ => ofA O K l e (f τ)) = toOD l O (ϖ.iTot t K f) :=
  (map_glue (toOD l O).toRingHom 0 (fun τ => by rw [add_zero]; rfl) fun τ => by
    rw [sub_zero]; exact (ϖ.iHat_ofA O K _).symm).symm
end GlobalTheory.BKReal.PiSys
