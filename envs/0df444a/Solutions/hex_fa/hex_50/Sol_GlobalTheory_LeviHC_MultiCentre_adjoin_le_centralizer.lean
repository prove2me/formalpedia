-- Prove2me | solution 1 for GlobalTheory.LeviHC.MultiCentre.adjoin_le_centralizer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:09:03.638202+00:00
-- url     : https://prove2.me/submissions/aeb08482-89a5-48c3-a750-e0e84a75a471

import Mathlib
import Definitions.hex_6d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockMatrixMulVecBasis
import Definitions.hex_f0.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentreGeneratedByGelfand

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar
open GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.LeviHC
open GlobalTheory GlobalTheory.LeviHC GlobalTheory.LeviHC.MultiCentre
variable {A : Type} [Ring A] [Algebra ℂ A] {n : ℕ}
namespace GlobalTheory.LeviHC.MultiCentre
theorem _root_.solution {S T : Set A} (h : ∀ x ∈ S, ∀ y ∈ T, y * x = x * y) :
    Algebra.adjoin ℂ S ≤ Subalgebra.centralizer ℂ T :=
  Algebra.adjoin_le fun x hx => (Subalgebra.mem_centralizer_iff ℂ).2 fun y hy => h x hx y hy
end GlobalTheory.LeviHC.MultiCentre
