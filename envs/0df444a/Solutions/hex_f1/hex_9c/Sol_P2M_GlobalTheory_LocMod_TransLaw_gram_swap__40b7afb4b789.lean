-- Prove2me | solution 1 for P2M_GlobalTheory_LocMod_TransLaw_gram_swap__40b7afb4b789
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-07T21:54:28.588012+00:00
-- url     : https://prove2.me/submissions/bb685678-0779-45f1-a259-0d810f323dd3

import Mathlib
import Definitions.hex_2f.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsUnitarySupportedAtPlaceOfMulEqIdem
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_a7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CmHostImaginaryGeneratorNeZero
import Definitions.hex_75.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocalFlatMapTranslationLawsJacobiToBesselFree
import Theorems.hex_1e.hex_36.Thm_GlobalTheory_MixModel_gram_conjTranspose
import Theorems.hex_58.hex_2b.Thm_GlobalTheory_OrientedSmall_gram_conjTranspose


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.LocMod
open GlobalTheory GlobalTheory.LocMod GlobalTheory.LocMod.TransLaw
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (p : Place D k)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.LocMod.TransLaw
theorem _root_.solution (S : HSp D) {l m : ℕ} {M : Matrix (Fin S.rank) (Fin l) D.host.E} {N : Matrix (Fin S.rank) (Fin m) D.host.E}
    {Z : Matrix (Fin l) (Fin m) D.host.E} (h : Mᴴ * S.gram * N = Z) : Nᴴ * S.gram * M = Zᴴ := by
  rw [← h, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, gram_conjTranspose, Matrix.mul_assoc]
end GlobalTheory.LocMod.TransLaw
