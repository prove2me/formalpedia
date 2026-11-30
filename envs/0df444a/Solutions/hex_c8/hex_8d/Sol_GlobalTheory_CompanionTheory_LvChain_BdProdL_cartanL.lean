-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LvChain.BdProdL.cartanL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T16:40:38.498322+00:00
-- url     : https://prove2.me/submissions/ee3cacd1-8068-4ea2-bda7-7f57260202c2

import Mathlib
import Definitions.hex_b9.hex_7e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_InjectiveDecompositionAction
import Definitions.hex_cc.hex_c2.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_FarRegularity_LKTExists
import Definitions.hex_1a.hex_f8.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_DifferentialBoundedSupport
import Definitions.hex_92.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwLMulSelf
import Definitions.hex_fb.hex_a3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_BoundaryCreationAnticommutator
import Definitions.hex_16.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BoundaryProdCreationLeviChains
import Theorems.hex_bb.hex_9d.Thm_GlobalTheory_CompanionTheory_LvChain_BdProdL_part_oneL
import Theorems.hex_3d.hex_82.Thm_GlobalTheory_CompanionTheory_LvChain_BdProdL_part_twoL
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.LvChain
open CompanionTheory.D.LK (Pos)
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LvChain GlobalTheory.CompanionTheory.LvChain.BdProdL
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.CompanionTheory.LvChain.BdProdL
theorem _root_.solution (S : Lt n → Prop) (E1 E2 : Fin n → Fin n → Module.End ℂ V) {e : Lt n} (he : S e) :
    (bdL S E1 E2 * creL e + creL e * bdL S E1 E2 : Module.End ℂ (Cq n V)) =
      liftL n (xL E1 E2 e) + adS S e.1 e.2.1.1 e.2.1.2 := by
  have h₁ := part_oneL S E1 E2 he
  have h₂ := part_twoL (V := V) S he
  unfold bdL
  rw [add_mul, mul_add, add_add_add_comm, h₁, h₂]
end GlobalTheory.CompanionTheory.LvChain.BdProdL
