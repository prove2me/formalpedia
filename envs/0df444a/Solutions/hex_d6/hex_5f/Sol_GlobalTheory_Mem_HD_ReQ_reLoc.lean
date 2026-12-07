-- Prove2me | solution 1 for GlobalTheory.Mem.HD.ReQ.reLoc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:28:33.181536+00:00
-- url     : https://prove2.me/submissions/27bc1072-7c68-4a15-adef-1dfb9c2ff24d

import Mathlib
import Definitions.hex_f6.hex_19.Def_Formalism_LocalToGlobal_Divisibility_QLocTied
import Definitions.hex_03.hex_44.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_HostPins
import Definitions.hex_cc.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterUnramifiedAeAndExistsLevel
import Definitions.hex_23.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTypeDimensionAndLocalIntegralsDegreeOneStatement
import Definitions.hex_e3.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SingleBlockDoublingIntegralValueStatement
import Definitions.hex_88.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TupleCharRamifiedAtAllPrimesOverPlaceStatement
import Definitions.hex_50.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RamifiedRationalPrimesOfTupleBaseTupleEqEmpty
import Theorems.hex_79.hex_25.Thm_GlobalTheory_Mem_HD_ReQ_absNorm_Pv
import Theorems.hex_16.hex_1e.Thm_Formalism_E_FockPermanent_deg1
import Theorems.hex_9d.hex_27.Thm_Formalism_L2_DIV_isDel_delQ
import Theorems.hex_f6.hex_ce.Thm_Formalism_L2_DIV_isNu_nuP
import Theorems.hex_a3.hex_5d.Thm_Formalism_L2_DIV_nuP_succ
import Theorems.hex_b1.hex_84.Thm_GlobalTheory_T_singleBlock_doublingIntegral_value


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DoubleCosetMeasures Formalism.L2.Host Formalism.L2.DIV Formalism.L2.DIV.QLoc GlobalTheory.Mem.HD
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.HD GlobalTheory.Mem.HD.ReQ
variable {D : D7} {C : CharFrame D} {nch : NChoice D}
variable (Tp : TupTied D C nch) (hp : TupPins Tp) (Pv : HeightOneSpectrum (𝓞 D.host.F) → HeightOneSpectrum (𝓞 D.host.E))
  (hPv : ∀ v, Pv v ∈ aboveF (L := D.host.E) D.host.F v)
namespace GlobalTheory.Mem.HD.ReQ
theorem _root_.solution (Z₀ : DivX D) : QLocTiedC (reducedDivisorCharacter Tp hp Pv hPv Z₀) Pv := by
  refine ⟨fun μ v => hPv _, ?_⟩
  refine
    { qv_eq := fun μ v => absNorm_Pv Tp hp Pv hPv μ v
      deg1 := fun μ v => chosenPrimeAbove_ramifiedPlace_degreeOne Tp hp Pv hPv μ v
      ram := fun μ v => ram_Pv Tp hp Pv hPv μ v
      off_g := fun μ v => offg_Pv Tp hp Pv hPv μ v
      nu_eq := fun μ v i => ?_
      typeDim_eq := fun μ v j _ => (stepEx Tp hp Pv hPv μ v j).1.choose_spec
      ZQ_eq := fun μ v j _ => (stepEx Tp hp Pv hPv μ v j).2.choose_spec
      quotientLocalValueFirst_eq := fun μ v j _ _ => GlobalTheory.T.singleBlock_doublingIntegral_value D.host.E (Pv v.1) (chosenPrimeAbove_ramifiedPlace_degreeOne Tp hp Pv hPv μ v) _ _
        (isDel_delQ Tp μ (ram_Pv Tp hp Pv hPv μ v)) (isNu_nuP C (offg_Pv Tp hp Pv hPv μ v) j) D.R.r D.R.t one_le_letterBlockLength }
  show ((nuP C (Pv v.1) (i.1 + 1) (piP (Pv v.1)) : ℂˣ) : ℂ) = _
  rw [nuP_succ]
  rfl
end GlobalTheory.Mem.HD.ReQ
