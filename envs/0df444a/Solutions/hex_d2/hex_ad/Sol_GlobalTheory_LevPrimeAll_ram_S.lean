-- Prove2me | solution 1 for GlobalTheory.LevPrimeAll.ram_S
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T08:24:44.291462+00:00
-- url     : https://prove2.me/submissions/62b5c0ac-8061-4b8d-9900-fe8f7aee3475

import Mathlib
import Definitions.hex_55.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SmallPair
import Definitions.hex_0e.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawLevelPrimeLawDoubleStepStatement
import Definitions.hex_b8.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LevelPrimeLawLastTwoStepsAllTuplesStatement
import Definitions.hex_42.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RamifiedOperatorsBijectiveAtPlaces
import Definitions.hex_9f.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeesawLevelPrimeLawAllTuples
import Theorems.hex_0e.hex_ef.Thm_GlobalTheory_LevPrimeAll_ram_sOp
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_57.hex_f2.Thm_GlobalTheory_SplitCentral_hinj
import Theorems.hex_5f.hex_a0.Thm_GlobalTheory_UnfoldRat_unfold


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel IsLocalRing GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.SeeSaw GlobalTheory.FinPl
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LevPrimeAll
variable {D : D7}
namespace GlobalTheory.LevPrimeAll
theorem _root_.solution {c : Comm D} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {ι : Type}
    (o : TDat c k ι) (hinj : Function.Injective fun i => (o.p i).v) (ε : ℕ → ι → 𝓀[k]ˣ) (j : ℕ) (φ : GA D (c.X j) → ℂ)
    (hφ : φ ∈ o.Ram j) : o.S ε j φ ∈ o.Ram j := by
  unfold TDat.S
  induction o.I with
  | nil => exact hφ
  | cons i l ih => exact ram_sOp (o.β j) (o.Q j) hinj o.q (o.χ i) (o.hχ i) (ε j i) i _ ih
end GlobalTheory.LevPrimeAll
