-- Prove2me | solution 1 for Formalism.IndefR.TopMult.evL_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T16:36:40.50082+00:00
-- url     : https://prove2.me/submissions/b9cebfb9-18e9-4ae8-8dfb-fbaccaab8630

import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_93.hex_c7.Def_Formalism_LocalToGlobal_IndefiniteReal_IsMultMapUnivZero
import Definitions.hex_77.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GinfCSecondCountable
import Definitions.hex_89.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ContinuousSplitInv
import Definitions.hex_64.hex_3e.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedDef
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_IndefiniteReal_TopMult
import Theorems.hex_3b.hex_9a.Thm_Formalism_IndefR_TopMult_evL_tprod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.Lev
open scoped TensorProduct InnerProductSpace
open Formalism Formalism.IndefR Formalism.IndefR.TopMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar} (θ : Datum.InfFam D) (M : DSModel V S) (c : CoefA V)
  (pr : c.W →ₗ[ℂ] SmT M →ₗ[ℂ] ℂ)
variable {θ M c pr}
variable {J' : Subgroup (Bridge.Gf V)} {χ' : J' →* ℂˣ} {F : Bridge.Gf V → c.W}
namespace Formalism.IndefR.TopMult
theorem _root_.solution (T : MMap M) (ℓ : SmT M →ₗ[ℂ] ℂ) (x : GA D V) (h : ∀ v, ℓ (PiTensorProduct.tprod ℂ v) = T v x) :
    ℓ = evL T x := by
  apply PiTensorProduct.ext
  ext v
  rw [LinearMap.compMultilinearMap_apply, LinearMap.compMultilinearMap_apply, h, evL_tprod]
end Formalism.IndefR.TopMult
