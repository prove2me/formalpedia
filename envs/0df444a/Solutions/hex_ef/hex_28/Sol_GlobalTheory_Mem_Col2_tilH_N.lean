-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.tilH_N
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T15:19:49.398661+00:00
-- url     : https://prove2.me/submissions/624b426d-ff3b-4e3f-9031-768d443db5b3

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_8c.hex_93.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExtUHInjective
import Theorems.hex_1a.hex_5a.Thm_GlobalTheory_Mem_Col2_Lsh_empty
import Theorems.hex_39.hex_94.Thm_Formalism_L2_Col_DecoSet_til_val


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Matrix
variable {E : Type} [Field E] [NumberField E] [StarRing E] {N n : ℕ} (hN : N = n + 1)
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
variable (d : DecoSet E n ∅ SG) {pi : 𝓞 E} (hT : ∀ P : ST, cO E pi ∉ P.1.asIdeal) (hG : ∀ w : SG, pi ∉ w.1.asIdeal)
include hT hG
namespace GlobalTheory.Mem.Col2
theorem _root_.solution (x : Sp E N) : x ∈ (DecoSet.tilH (ST := ST) hN pi d).1.N ↔
    iniH hN x ∈ d.1.Lsh ∧ x (Br.iL hN) ∈ (1 : Submodule (𝓞 E) E) := by
  subst hN
  show x ∈ (DecoSet.til (ST := ST) pi d).1.N ↔ _
  rw [DecoSet.til_val d hT hG, Lsh_empty, Submodule.mem_one]
  exact mem_tilN _ _
end GlobalTheory.Mem.Col2
