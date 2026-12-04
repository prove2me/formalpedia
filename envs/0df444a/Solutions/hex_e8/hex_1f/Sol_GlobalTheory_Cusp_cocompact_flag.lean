-- Prove2me | solution 1 for GlobalTheory.Cusp.cocompact_flag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:36:37.664632+00:00
-- url     : https://prove2.me/submissions/44cf7ea5-9b6e-4f99-a827-861e6cb98462

import Mathlib
import Definitions.hex_32.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfBoundedContinuousInvariant
import Definitions.hex_68.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsotropicUnipotentRadicalsRationalCocompact
import Definitions.hex_93.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemExtSubSpanDepth
import Theorems.hex_f5.hex_da.Thm_GlobalTheory_Cusp_FlagCocompact_unip_cocompact
import Theorems.hex_67.hex_05.Thm_GlobalTheory_AdelicU_GQ_eq
import Theorems.hex_2d.hex_31.Thm_GlobalTheory_AutFunCompare_GQ_eq
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Cusp
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory GlobalTheory.AutomorphicL2Unitary GlobalTheory.Mem.Th
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Cusp
theorem _root_.solution : ∀ (D : D7) (V : HSp D) (𝔉 : IsoFlag V), Cocompact (GQ V) (NA 𝔉) := fun D V 𝔉 => by
  rw [AutFunCompare.GQ_eq]
  exact FlagCocompact.unip_cocompact D.sp.cm 𝔉
end GlobalTheory.Cusp
