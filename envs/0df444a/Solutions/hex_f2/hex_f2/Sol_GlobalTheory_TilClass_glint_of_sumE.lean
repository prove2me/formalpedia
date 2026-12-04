-- Prove2me | solution 1 for GlobalTheory.TilClass.glint_of_sumE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:00:31.331623+00:00
-- url     : https://prove2.me/submissions/344fe0d4-dced-4dbd-987f-8c333d72a583

import Mathlib
import Definitions.hex_f9.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CongruenceLevelEqDepthSucc
import Definitions.hex_6d.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_IntegralGLSuccEmbeddingMemParahoricTimesPrincipa
import Definitions.hex_d2.hex_74.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LevelChainSharpColumnValuationOwnChainIff
import Definitions.hex_b5.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StatementWithTransposeOfBranching
import Definitions.hex_90.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelPrimeDiamondPreservesComplexForms
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_30.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TilLatticesOfLevel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TilClass
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2
open GlobalTheory.TopStep (sumE prH extI redGL)
variable {E : Type} [Field E] [NumberField E] [StarRing E] {N n : ℕ} (hN : N = n + 1)
  {ST SG Q : Finset (HeightOneSpectrum (𝓞 E))}
namespace GlobalTheory.TilClass
theorem _root_.solution {P : HeightOneSpectrum (𝓞 E)} {g : Sp E n ≃ₗ[E] Sp E n} (h : sumE hN g 1 ∈ GLint E N P) :
    g ∈ GLint E n P := fun x => by
  let y : Sp E N := fun l => if hl : l.1 < n then x ⟨l.1, hl⟩ else 0
  have y1 : prH E hN y = x := funext fun i => dif_pos i.2
  have y2 : y (Br.iL hN) = 0 := dif_neg (lt_irrefl _)
  have h2 := h y
  rw [TopStep.mem_stdAt_succ hN, TopStep.mem_stdAt_succ hN, TopStep.prH_sumE, TopStep.sumE_last, y1, y2, mul_zero] at h2
  exact (and_congr_left_iff.1 h2) TopStep.intAt_zero
end GlobalTheory.TilClass
