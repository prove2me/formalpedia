-- Prove2me | Theorems.hex_0d.hex_96.Thm_GlobalTheory_SelfConjMem_en_eq
-- name    : GlobalTheory.SelfConjMem.en_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:49:50.430537+00:00
-- url     : https://prove2.me/theorems/0d96dcd4-c14e-5520-bdee-b36522fafee3
-- title:
--   Self Conj Mem: en eq
-- statement:
--   The Self Conj Mem construction uses the en eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/BlockProdMemAtSelfConjPlaces.lean#L258-L268
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/BlockProdMemAtSelfConjPlaces.lean#L258-L268

import Mathlib
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_96.hex_91.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_GapParts
import Definitions.hex_1e.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ProdDetMemHaO
import Definitions.hex_22.hex_57.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BlockProdMemAtSelfConjPlaces
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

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
variable {C : Type} [Field C] {V : VF C} {m : ZMod 2 → ℕ} {J : Fin 2 → Type} [∀ g, Fintype (J g)]
  (X : RowData C V 2 (fun _ => Σ s : ZMod 2, Fin (m s)) J) (F : RF.Flag X)

theorem GlobalTheory.SelfConjMem.en_eq (hty : ∀ g c, (X.G g).ty (Sum.inl c) = c.1 + sh g) (hen : ∀ g a q, ((F.en g a q).2 : ℕ) = q)
    (g : Fin 2) (s : ZMod 2) (q : Fin (X.rkF g (s + sh g))) (i : Fin (m s)) (h : (q : ℕ) = i) :
    F.en g (s + sh g) q = ⟨s, i⟩ := by sorry
