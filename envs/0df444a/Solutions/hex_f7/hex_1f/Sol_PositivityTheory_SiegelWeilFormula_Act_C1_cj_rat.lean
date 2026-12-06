-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Act.C1.cj_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:17:45.597301+00:00
-- url     : https://prove2.me/submissions/b1de153b-7c9b-46de-99ec-ddff717eafb1

import Definitions.hex_b2.hex_6b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_ContinuousCj
import Definitions.hex_3a.hex_0f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_FirstChernHodgeTateFacts
import Theorems.hex_87.hex_0c.Thm_PositivityTheory_SiegelWeilFormula_Act_C1_ratV_inc
import Theorems.hex_e3.hex_dc.Thm_PositivityTheory_SiegelWeilFormula_Act_C1_neg_incV
import Theorems.hex_39.hex_1e.Thm_PositivityTheory_SiegelWeilFormula_Act_C1_Au_inc
import Theorems.hex_70.hex_62.Thm_PositivityTheory_SiegelWeilFormula_Act_C1_Ap_inc
import Theorems.hex_94.hex_a3.Thm_P2M_PositivityTheory_SiegelWeilFormula_kunf_incM_mul__723c414932d5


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
theorem _root_.solution (hU : L.UData uM ν 𝓤) (hN : IsNMap d.b nb) {u : Fin L.n → AE F E} (hu : u ∈ L.ratV)
    {β : nA σ d.Y d.b} (hβ : β ∈ nF σ d.Y d.b) : cj hU hN u β ∈ nF σ d.Y d.b := by
  obtain ⟨v, rfl⟩ := ratV_inc hu
  obtain ⟨M, hM⟩ := Ap_inc hU v
  obtain ⟨T, hT⟩ := kunf.mem_nF_iff.1 hβ
  refine kunf.mem_nF_iff.2 ⟨A0 L (-v) * T * M, ?_⟩
  rw [cj_val, neg_incV, Au_inc, hT, hM, kunf.incM_mul', kunf.incM_mul']
end PositivityTheory.SiegelWeilFormula.Act.C1
