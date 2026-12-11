-- Prove2me | solution 1 for GlobalTheory.DefiniteRealZeta.exists_eigen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T21:01:48.090735+00:00
-- url     : https://prove2.me/submissions/784c6177-fd05-4a7b-9d2f-6ccc7cab978b

import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaOn
import Definitions.hex_0f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKernelReal
import Definitions.hex_2e.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepIntertwinesAction
import Definitions.hex_e5.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactOpenCompactAtInfinity
import Definitions.hex_a9.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanFiniteDimensional
import Definitions.hex_33.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzMemL2
import Definitions.hex_ec.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableThetaSumOfSchrodinger
import Definitions.hex_0e.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleDoublingPeriodSecond
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_a0.hex_2d.Thm_GlobalTheory_RealLift_Main_i_gen
import Theorems.hex_99.hex_9b.Thm_GlobalTheory_RealLift_Main_i_harm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling GlobalTheory.ThK.Bot
open GlobalTheory GlobalTheory.DefiniteRealZeta
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open GlobalTheory.RealLift GlobalTheory.RealLift.Main Formalism.BasicNotions.TH GlobalTheory.FockAlg
namespace GlobalTheory.DefiniteRealZeta
theorem _root_.solution {P Q R S : ℕ} {x t : ℚ} {N : GKMod R S} {p : Formalism.BasicNotions.TH.Pol P Q R S →ₗ[ℂ] N.V}
    (h : IsLift x t N p) (hN : Formalism.MainNotions.SchurIrreducible.IrrGK N) :
    ∃ f : Formalism.BasicNotions.TH.Pol P Q R S, f ≠ 0 ∧ ∀ X, IsKC X → fockAct1 P Q R S X f = ((x : ℂ) * X.trace) • f := by
  obtain ⟨μ, -, v, hv, -⟩ := i_gen P Q R S x t N p h hN.1
  obtain ⟨f, hf⟩ := i_harm P Q R S x t N p h _ v hv
  exact ⟨f, hf.2.2.1, hf.2.1⟩
end GlobalTheory.DefiniteRealZeta
