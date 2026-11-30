-- Prove2me | solution 1 for GlobalTheory.Cusp.IsoFlag.unip_single_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T02:30:56.529219+00:00
-- url     : https://prove2.me/submissions/846eb4d9-0642-4ed6-a61e-c2d213b15398

import Mathlib
import Definitions.hex_e4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsCuspFunIffConstTerm
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_dd.hex_96.Def_Development_AbelianVarietyTheory_Definitions_Foundations_WittIndexEqZeroIff
import Theorems.hex_4e.hex_a5.Thm_GlobalTheory_Cusp_trivOn_mono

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
open scoped TensorProduct
open NumberField IsDedekindDomain Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions Formalism.UG GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups GlobalTheory.AutFunCompare
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
open GlobalTheory.Cusp.IsoFlag
variable {V : HSpace E} (𝔉 : IsoFlag V)
variable (hc : CMData F E) (R : Type) [CommRing R] [Algebra F R]
variable {𝔉 hc R} {g : HA R hc.sig V.gram}
variable (𝔉 hc R)
variable {W : Submodule E V.V} (hW : IsIsotropic V W)
namespace GlobalTheory.Cusp.IsoFlag
theorem _root_.solution {i : Fin (𝔉.k + 1)} (hi : i ≠ 0) : (single (𝔉.isIsotropic hi)).unip hc R ≤ 𝔉.unip hc R := by
  intro g hg
  obtain ⟨h1, h2⟩ := mem_unip.1 hg
  refine mem_unip.2 ⟨fun j => ?_, trivOn_mono (𝔉.le_top i) 𝔉.iso (perp_anti (𝔉.le_top i)) h2⟩
  rcases le_or_gt i j.castSucc with h | h
  · exact trivOn_mono (𝔉.strictMono.monotone h) (𝔉.le_succ j) (𝔉.le_perp _ i) h2
  · exact trivOn_mono bot_le (𝔉.le_succ j) (𝔉.strictMono.monotone (Fin.castSucc_lt_iff_succ_le.1 h)) (h1 (0 : Fin 1))
end GlobalTheory.Cusp.IsoFlag
