-- Prove2me | Theorems.hex_0e.hex_8d.Thm_GlobalTheory_SelfConjMem_sum_co
-- name    : GlobalTheory.SelfConjMem.sum_co
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:50:16.483395+00:00
-- url     : https://prove2.me/theorems/0e8d3d10-adac-5af5-b58a-1827abf2ddd4
-- title:
--   Self Conj Mem: sum co
-- statement:
--   The Self Conj Mem construction uses the sum co property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/BlockProdMemAtSelfConjPlaces.lean#L157-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/BlockProdMemAtSelfConjPlaces.lean#L157-L177

import Mathlib
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_96.hex_91.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_GapParts
import Definitions.hex_1e.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ProdDetMemHaO
import Definitions.hex_22.hex_57.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BlockProdMemAtSelfConjPlaces
import Theorems.hex_c5.hex_6e.Thm_Formalism_MainNotions_G_EpDef_lt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators TensorProduct
open Classical NumberField IsDedekindDomain Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.L2.Pj Formalism.L2.DIV Formalism.BasicNotions GlobalTheory.RowLaw GlobalTheory.RowAt GlobalTheory.GoodDepth
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open GlobalTheory GlobalTheory.SelfConjMem
variable {C : Type} [Field C] {Ty : Type} {r : Ty → ℕ} {Orb : Type} [Fintype Orb] (tau : Orb → ZMod 2 → Ty)
  {N n : ℕ} (pl : Fin N × Fin 2 ↪ Fin n)

theorem GlobalTheory.SelfConjMem.sum_co (hinj : Function.Injective fun x : Orb × ZMod 2 => tau x.1 x.2)
    (gi : Orb → ZMod 2 → Matrix (Fin 2) (Fin 2) C) {M : Type} [AddCommGroup M] [Module C M] (f : Var r tau → M)
    (ρ : Fin N) (w : Var r tau) (col : Fin 2) :
    ∑ w', co tau pl gi (lt tau pl ρ w col) (ρ, w') • f w' = ∑ g, gi w.1 w.2.2.1 g col • f ⟨w.1, g, w.2.2⟩ := by sorry
