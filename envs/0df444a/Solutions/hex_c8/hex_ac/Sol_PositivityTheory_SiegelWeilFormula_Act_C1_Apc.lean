-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Act.C1.Apc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T03:59:56.64578+00:00
-- url     : https://prove2.me/submissions/753e5774-fa0f-49f1-b3fe-f2bc1917974e

import Definitions.hex_b2.hex_6b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_ContinuousCj
import Definitions.hex_3a.hex_0f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_FirstChernHodgeTateFacts
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_8c.hex_64.Thm_PositivityTheory_SiegelWeilFormula_Act_C1_Au_mul
import Theorems.hex_9f.hex_d1.Thm_PositivityTheory_SiegelWeilFormula_Act_C1_Au_zero
import Theorems.hex_5d.hex_bf.Thm_PositivityTheory_SiegelWeilFormula_Act_C1_frame_blk


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical ComplexOrder
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open GlobalTheory.Doubling (absE)
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Act PositivityTheory.SiegelWeilFormula.Act.C1
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {d : SD σ} {L : LD d} {uM : (Fin L.n → AE F E) → d.G} {ν : Measure (Fin L.n → AE F E)}
  {𝓤 : Set (Fin L.n → AE F E)} {nb : nA σ d.Y d.b → d.G}
namespace PositivityTheory.SiegelWeilFormula.Act.C1
theorem _root_.solution (hU : L.UData uM ν 𝓤) (u : Fin L.n → AE F E) : (Ap hU u).map (cA σ) = (Au L (-u))ᵀ := by
  have h1 : (Ap hU u).map (cA σ) * (Au L u)ᵀ = 1 := mul_eq_one_comm.1 (frame_blk d (inFrame_uM hU u))
  have h2 : (Au L u)ᵀ * (Au L (-u))ᵀ = 1 := by rw [← Matrix.transpose_mul, Au_mul, neg_add_cancel, Au_zero, Matrix.transpose_one]
  calc (Ap hU u).map (cA σ) = (Ap hU u).map (cA σ) * ((Au L u)ᵀ * (Au L (-u))ᵀ) := by rw [h2, Matrix.mul_one]
    _ = (Au L (-u))ᵀ := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
end PositivityTheory.SiegelWeilFormula.Act.C1
