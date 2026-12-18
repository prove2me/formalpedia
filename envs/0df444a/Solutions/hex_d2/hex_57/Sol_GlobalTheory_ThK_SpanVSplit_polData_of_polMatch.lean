-- Prove2me | solution 1 for GlobalTheory.ThK.SpanVSplit.polData_of_polMatch
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T02:07:25.093709+00:00
-- url     : https://prove2.me/submissions/e67b68da-f160-4cc3-b169-e9636340e246

import Mathlib
import Definitions.hex_96.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsLeSup
import Definitions.hex_6d.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitExistenceStatement
import Definitions.hex_20.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilConvergenceOfKernelStatement
import Definitions.hex_cc.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousThetaLiftTransfer
import Definitions.hex_6c.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftAdaptedInvariance
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_b0.hex_2e.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_subset
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_c6.hex_eb.Thm_GlobalTheory_BigCell_e1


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.SpanVSplit
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.ThK.SpanVSplit
theorem _root_.solution {a a' : ℕ} {B : Base F E} {G : Geo σ a a'} {X : Chars F E} {R : RealMaps F a a'}
    {Rf : FinMaps F a a'} {Φ : (Fin a × Fin (a + a') → AF F) → ℂ} {Φ' : (Fin a' × Fin (a + a') → AF F) → ℂ}
    (hPM : PolMatch B G X R Rf Φ Φ') : Φ ∈ PolData B G.M := by
  obtain ⟨T, -, m, m', f, φ, f', φ', hf, -, e1, -, -⟩ := hPM
  refine e1 ▸ Submodule.sum_mem _ fun i _ => Submodule.subset_span ?_
  exact ⟨f i, (hf i).1, φ i, (hf i).2.1,
    Filter.eventually_cofinite.2 (T.finite_toSet.subset fun v hv => by_contra fun hT => hv ((hf i).2.2 v hT)), rfl⟩
end GlobalTheory.ThK.SpanVSplit
