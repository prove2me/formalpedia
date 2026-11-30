-- Prove2me | solution 1 for GlobalTheory.PointFlag.rk_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T14:25:57.854341+00:00
-- url     : https://prove2.me/submissions/d84e0673-0c1a-4047-beaa-a06845ba5753

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_e4.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CanonicalLatticeFiltrationSizePropertiesStatement
import Definitions.hex_38.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NearTrivialPointwise
import Definitions.hex_84.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CanonicalFlagExistsUniqueSemistable
import Theorems.hex_c3.hex_98.Thm_Formalism_HN_plLat
import Theorems.hex_83.hex_3b.Thm_Formalism_HN_satBasic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
noncomputable section
open GlobalTheory GlobalTheory.PointFlag
variable {K V ι : Type} [Field K] [NumberField K] [StarRing K] [IsTotallyComplex K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] [Fintype ι] [DecidableEq ι] (b : Module.Basis ι K V)
  (X : InfinitePlace K → Matrix ι ι ℂ)
omit [IsTotallyComplex K]
namespace GlobalTheory.PointFlag
theorem _root_.solution (hX : ∀ v, IsUnit (X v).det) {A S : Submodule (𝓞 K) V} (hA : A.FG)
    (hS : IsSat (Formalism.HermitianLatticesTheory.realize b X) A S) (hne : S ≠ A) :
    rk (Formalism.HermitianLatticesTheory.realize b X) S < rk (Formalism.HermitianLatticesTheory.realize b X) A := by
  have hSB := satBasic (𝓞 K) V _ (Formalism.HermitianLatticesTheory.realize b X) A (plLat K V ι b X hX A hA).1
  refine lt_of_le_of_ne (hSB.2.2.2.2.2.2.2 S hS).2.1 (fun h => hne ?_)
  exact (hSB.2.2.1 S A hS hS.1 le_rfl h.symm).symm
end GlobalTheory.PointFlag
